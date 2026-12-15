import VerifiedTalmud.Catalog
/-! 66b:9. Pappa preserves collection despite failure of automatic acquisition. Model the recoverable amount from this land alone as limited by both debt and land value. Taking the whole value would exceed the security claim. The excess remains outside the collectible amount. -/
namespace Talmud.PappaDistinguishesSecurityFromOwnership
open Catalog

def words : List String := ["ואמר", "רב", "פפא", "אף", "על", "גב", "דאמור", "רבנן", "אסמכתא", "לא", "קניא", "אפותיקי", "הויא", "למיגבא", "מינה"]

abbrev recovery (debt value : Nat) := min debt value

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (d v : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 8 = ["אף", "על", "גב", "דאמור", "רבנן", "אסמכתא", "לא", "קניא"] ∧
     (words.drop 11).take 4 = ["אפותיקי", "הויא", "למיגבא", "מינה"]) ∧
    (recovery d v ≤ d ∧ recovery d v ≤ v) := by
  refine ⟨by decide, ?_⟩
  unfold recovery; omega

theorem consequence (d v : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 8).take 3 = ["אסמכתא", "לא", "קניא"]) ∧
    (d < v → recovery d v = d ∧ recovery d v < v) := by
  refine ⟨by decide, ?_⟩
  unfold recovery; omega

end Talmud.PappaDistinguishesSecurityFromOwnership
