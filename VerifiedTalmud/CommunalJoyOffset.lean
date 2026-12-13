import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 9:12:4. Rabbi Yose son of Abun transmits in Rav Huna’s name an earlier practice of answering each communal trouble with joy.
MODEL: Under the translation’s compensating reading assume distinct occasions for separate troubles. Count opportunities, not emotional effects.
-/
namespace Talmud.CommunalJoyOffset
open Catalog

def test (v w : Person) (t j : Nat) := v=«rebbi-yose-b-rebbu-abun» ∧ w=«rav-huna» ∧ (t≤j)

theorem criterion (t j a b : Nat) (q : test «rebbi-yose-b-rebbu-abun» «rav-huna» t j) (k : test «rebbi-yose-b-rebbu-abun» «rav-huna» a b) :
    test «rebbi-yose-b-rebbu-abun» «rav-huna» (t+a) (j+b) ∧ (j+b-(t+a)=(j-t)+(b-a)) := by
  simp [test,«rebbi-yose-b-rebbu-abun»,«rav-huna»] at * <;> grind

theorem boundary (t j k : Nat) (q : test «rebbi-yose-b-rebbu-abun» «rav-huna» t j) (h : k≤j) :
    test «rebbi-yose-b-rebbu-abun» «rav-huna» t (j-k) ↔ k≤j-t := by
  simp [test,«rebbi-yose-b-rebbu-abun»,«rav-huna»] at * <;> grind

end Talmud.CommunalJoyOffset
