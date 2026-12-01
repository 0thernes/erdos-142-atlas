import FiniteFrontier

#eval Erdos142Finite.r 4 6
#eval Erdos142Finite.r 4 7
#eval Erdos142Finite.apFreeMask 4 6 63
#eval Erdos142Finite.apFreeMask 4 6 47
#eval Erdos142Finite.maskSize 6 47
#eval (List.range (2 ^ 6)).filter (Erdos142Finite.apFreeMask 4 6) |>.length
