from pathlib import Path
import sys
import numpy as np
from check_upper import check

n = int(sys.argv[1])
scale = 10**12
h = np.load(f'factor{n}.npy')
path = Path(f'upper{n}.txt')
with path.open('w', encoding='ascii', newline='\n') as f:
    print(n, h.shape[1], scale, file=f)
    for row in h:
        print(*(int(round(x*scale)) for x in row), file=f)
check(path)
