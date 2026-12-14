import VerifiedTalmud.Catalog
/-! 56b:12–13. “Their fat” and “their blood” teach that the firstborn, the animal tithe and the Paschal offering need placing of blood and burning of parts: three kinds with one placement each. The flags mark learning from the burnt offering and placement against the base. Learning “sprinkling” from the burnt offering, the placement is valid only against the base. -/
namespace Talmud.BloodOfLesserOfferingsAtTheBase
open Catalog

def paragraph12 : List String := ["גמ׳", "מאן", "תנא", "אמר", "רב", "חסדא", "ר'", "יוסי", "הגלילי", "היא", "דתניא", "ר'", "יוסי", "הגלילי", "אומר", "חלבו", "לא", "נאמר", "אלא", "חלבם", "דמו", "לא", "נאמר", "אלא", "דמם", "לימד", "על", "בכור", "ומעשר", "ופסח", "שטעונין", "מתן", "דמים", "ואימורין", "לגבי", "מזבח"]
def paragraph13 : List String := ["כנגד", "היסוד", "מנא", "לן", "א\"ר", "אליעזר", "אתיא", "זריקה", "זריקה", "מעולה"]

def words : List String := paragraph12 ++ paragraph13
abbrev placements (kinds perKind : Nat) : Nat := kinds * perKind
abbrev bloodRuleLike (learnsFromBurnt againstBase : Bool) := !learnsFromBurnt || againstBase

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 4).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 6).take 3 = ["ר'", "יוסי", "הגלילי"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 25).take 5 = ["לימד", "על", "בכור", "ומעשר", "ופסח"]) ∧
    (k = 3 → placements k 1 = 3) := by
  refine ⟨by decide, ?_⟩
  unfold placements
  omega

theorem consequence (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 42).take 4 = ["אתיא", "זריקה", "זריקה", "מעולה"]) ∧
    (bloodRuleLike true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BloodOfLesserOfferingsAtTheBase
