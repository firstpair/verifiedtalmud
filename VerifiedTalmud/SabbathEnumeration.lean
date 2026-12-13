import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 7:11:2. Rabbi Yose son of Abun distinguishes individual labors under deliberate awareness of both Sabbath and the acts.
MODEL: Partition the distinct labors performed into two disjoint blocks. Compare counting by labor with a single Sabbath heading, without inferring the total number of categories.
-/
namespace Talmud.SabbathEnumeration
open Catalog

def test (v : Person) (a b counted : Nat) := v=«rebbi-yose-b-rebbu-abun» ∧ counted=a+b

theorem compression (a b c : Nat) (h : test «rebbi-yose-b-rebbu-abun» a b c) (p : 0<a) (q : 0<b) :
    1<c ∧ c-1=(a-1)+(b-1)+1 := by
  simp [test] at * <;> omega

theorem stable (a b c k : Nat) (h : test «rebbi-yose-b-rebbu-abun» a b c) :
    test «rebbi-yose-b-rebbu-abun» (a+k) (b-k) c ↔ k≤b := by
  simp [test] at * <;> omega

end Talmud.SabbathEnumeration
