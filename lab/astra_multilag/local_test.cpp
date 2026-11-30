// Reuse the audited D19 graph and its enumeration, without invoking its CLI.
#define main phase_breaks_cli
#include "../astra_phase_breaks/phase.cpp"
#undef main

int main(int argc, char** argv) {
    const Graph graph;
    const auto n = graph.to.size();
    std::vector<int> h(n);
    for (Index u = 0; u < n; ++u) h[u] = 7*graph.base[u];
    for (unsigned round=1; ; ++round) {
        bool changed=false;
        for (Index u=0; u<n; ++u) {
            const Index e=graph.to[u], v=e & index_mask;
            int candidate=h[v]-50;
            if (e & one) candidate=std::max(candidate,h[v+1]+118+7*int(bool(e&marker))+int(bool(e&marker21)));
            if (candidate>h[u]) {h[u]=candidate; changed=true;}
        }
        if (!changed) break;
        if (round>=400) throw std::runtime_error("base potential failed");
    }
    std::vector<Word> words;
    words.reserve(n);
    enumerate(0,0,words);
    std::vector<int> delta_one(n);
    std::vector<std::uint16_t> slack_zero(n),slack_one(n);
    for (Index u=0; u<n; ++u) {
        const Index e=graph.to[u], v=e & index_mask;
        const int z=h[u]-h[v]+50;
        const int o=(e & one) ? h[u]-h[v+1]-118-7*int(bool(e&marker))-int(bool(e&marker21)) : 0;
        if (z<0 || o<0 || z>65535 || o>65535) throw std::runtime_error("bad paired potential");
        slack_zero[u]=z; slack_one[u]=o;
        const Word w=words[u];
        auto local = [w](unsigned d) {
            const int recent=w&1, past=(w>>(d-1))&1, before=(w>>d)&1;
            return recent*(1-past)-past*before;
        };
        delta_one[u]=756-1390*int(bool(e&marker21))-98*int(bool(e&marker))
                     +2064*(local(27)+2*local(21));
    }
    std::vector<Word>().swap(words);
    for (int arg=1; arg<argc; ++arg) {
        const int scale=std::stoi(argv[arg]);
        if (scale<1390 || scale>100000) throw std::runtime_error("scale outside bounds");
        std::vector<int> correction(n,0);
        bool finished=false;
        for (unsigned round=1; round<=480; ++round) {
            bool changed=false;
            Index high=0;
            for (Index u=0; u<n; ++u) {
                const Index e=graph.to[u], v=e & index_mask;
                int val=correction[v]-scale*slack_zero[u]+12;
                if (e & one) val=std::max(val,correction[v+1]-scale*slack_one[u]+delta_one[u]);
                if (val>correction[u]) {
                    if (val>100000000) throw std::runtime_error("correction safety cap");
                    changed=true; correction[u]=val;
                    if (val>correction[high]) high=u;
                }
            }
            if (!changed) {
                int minimum=std::numeric_limits<int>::max(), maximum=0;
                std::size_t edges=0;
                for (Index u=0; u<n; ++u) {
                    const Index e=graph.to[u], v=e & index_mask;
                    const int hu=scale*h[u]+correction[u];
                    maximum=std::max(maximum,hu);
                    for (unsigned b=0; b<=unsigned(bool(e&one)); ++b) {
                        const int hv=scale*h[v+b]+correction[v+b];
                        const int weight= b ? scale*(118+7*int(bool(e&marker))+int(bool(e&marker21)))+delta_one[u]
                                            : -50*scale+12;
                        minimum=std::min(minimum,hu-hv-weight);
                        ++edges;
                    }
                }
                if (minimum<0 || edges!=graph.edge_count) throw std::runtime_error("edge certificate failed");
                std::cout<<"certificate "<<scale<<' '<<round<<' '<<edges<<' '<<minimum<<' '<<maximum<<std::endl;
                finished=true; break;
            }
            if (round%24==0) {
                std::unordered_map<Index,std::size_t> seen; std::string path;
                std::vector<int> weights; Index u=high;
                for (unsigned j=0; j<4096; ++j) {
                    auto inserted=seen.emplace(u,j);
                    if (!inserted.second) {
                        std::int64_t score=0;
                        for (auto k=inserted.first->second; k<weights.size(); ++k) score+=weights[k];
                        if (score>0) {
                            std::cout<<"counterexample "<<scale<<' '<<score<<' '<<path.substr(inserted.first->second)<<std::endl;
                            finished=true;
                        }
                        break;
                    }
                    const Index e=graph.to[u],v=e&index_mask;
                    const int wz=12-scale*slack_zero[u], wo=delta_one[u]-scale*slack_one[u];
                    const bool b=(e&one) && correction[v+1]+wo>=correction[v]+wz;
                    path.push_back(b ? '1' : '0'); weights.push_back(b ? wo : wz); u=v+b;
                }
                if (finished) break;
            }
        }
        if (!finished) std::cout<<"undecided "<<scale<<std::endl;
    }
}
