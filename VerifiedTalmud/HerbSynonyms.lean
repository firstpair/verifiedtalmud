import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 39a:5. Rabbi Yose identifies two pairs of names as synonyms in Rabbi Meir’s additions.
MODEL: Model the stated identifications among four forms, without deciding modern taxonomy or requiring distinct classes.
-/
namespace Talmud.HerbSynonyms
open Catalog

def test (v : Person) (asvas tura mar yeroar : Nat) := v=«rabbi-yose-b-chalafta» ∧ asvas=tura ∧ mar=yeroar

theorem cross (a b c d : Nat) (h : test «rabbi-yose-b-chalafta» a b c d) :
    (a=c ↔ b=d) ∧ (a=d ↔ b=c) := by
  simp [test] at * <;> omega

theorem unique (a b c d x y : Nat) (h : test «rabbi-yose-b-chalafta» a b c d) (k : test «rabbi-yose-b-chalafta» a x c y) :
    x=b ∧ y=d := by
  simp [test] at * <;> omega

end Talmud.HerbSynonyms
