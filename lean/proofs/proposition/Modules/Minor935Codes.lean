import Minor935Arithmetic

namespace Minor935Fast

def numberLabel (data : Array ℕ) (i : ℕ) : ℕ := (data[i]?).getD 0

abbrev siteCode (K r a v : ℕ) : ℕ :=
  if v = 0 then 1 else
  if v < K then if r/K^a%K = v then 1 else 0 else
  if r/K^(a+1)%K = v-K+1 then 1 else 0

def bit (K r c : ℕ) : ℕ :=
  let w := 2*K-1
  siteCode K r 0 (c%w) * (siteCode K r 2 (c/w%w) * siteCode K r 4 (c/w^2%w))

def sparseRow (ix : List ℕ) : Minor935.Row := ix.map fun i => (i,1)

def siteChoices (K r a : ℕ) : List ℕ :=
  [0, r/K^a%K, (r/K^(a+1)%K)+(K-1)].filter (fun v => siteCode K r a v == 1)

def allowedCodes (K r : ℕ) : List ℕ :=
  let w := 2*K-1
  (siteChoices K r 0).flatMap fun i =>
    (siteChoices K r 2).flatMap fun j =>
      (siteChoices K r 4).map fun k => i+w*j+w*w*k

end Minor935Fast
