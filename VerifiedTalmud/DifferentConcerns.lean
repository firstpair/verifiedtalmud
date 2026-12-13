import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 84b:14-15. Rav and Mar son of Ravina declined their sons’ assistance. The Gemara distinguishes an accidental parental offense from an ordinary one.
MODEL: Model the concern through a distinction between ordinary and parental liability. Count only hypothetical accidental offenses, not practical care.
-/
namespace Talmud.DifferentConcerns
open Catalog

def test (v : Person) (parent other files special : Nat) := (v=«rav» ∨ v=«mar-b-ravina») ∧ parent+other=files ∧ special=parent

theorem criterion (p o f s : Nat) (h : test «rav» p o f s) :
    f-s=o ∧ (s=f ↔ o=0) := by
  simp [test,«rav»,«mar-b-ravina»] at * <;> grind

theorem boundary (p o f s k : Nat) (h : test «rav» p o f s) :
    test «mar-b-ravina» (p-k) (o+k) f (s-k) ↔ k≤p := by
  simp [test,«rav»,«mar-b-ravina»] at * <;> grind

end Talmud.DifferentConcerns
