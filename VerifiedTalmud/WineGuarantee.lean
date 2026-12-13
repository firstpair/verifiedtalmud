import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 66a:1-6. Geneiva’s four hundred from wine is read as strengthening collection.
MODEL: Use the English interpretation of designated property. Model cover by two stores at fixed monetary values and leave other claims aside.
-/
namespace Talmud.WineGuarantee
open Catalog

def test (v : Person) (first second : Nat) := v=«geniva» ∧ 400≤first+second

theorem dependence (a b : Nat) :
    (test «geniva» a b ∧ ¬test «geniva» a 0 ∧ ¬test «geniva» 0 b) ↔ a<400 ∧ b<400 ∧ 400-a≤b := by
  simp [test] at * <;> omega

theorem shock (a b k : Nat) (h : test «geniva» a b) (p : k≤a) :
    test «geniva» (a-k) b ↔ k≤a+b-400 := by
  simp [test] at * <;> omega

end Talmud.WineGuarantee
