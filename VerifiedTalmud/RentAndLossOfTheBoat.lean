import VerifiedTalmud.Catalog
/-! 69b:11–12. Let b be the base rent and let the mast add r before and s after the improvement. The flags record a fixed rent and liability for loss falling on the renter. The questioners hold that the two do not go together. Rav Kahana, one of them, is unnamed because several sages bear the name. -/
namespace Talmud.RentAndLossOfTheBoat
open Catalog

def paragraph11 : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "פעמים", "שמפריז", "על", "חנות", "לצור", "בה", "צורה", "ספינה", "לעשות", "לה", "איסקריא", "חנות", "לצור", "בה", "צורתא", "דצבו", "בה", "אינשי", "והוי", "אגרא", "טפי", "ספינה", "לעשות", "לה", "איסקריא", "כיון", "דשפירא", "איסקריא", "טפי", "אגרא", "טפי"]
def paragraph12 : List String := ["ספינתא", "אמר", "רב", "אגרא", "ופגרא", "אמרו", "ליה", "רב", "כהנא", "ורב", "אסי", "לרב", "אי", "אגרא", "לא", "פגרא", "אי", "פגרא", "לא", "אגרא", "שתיק", "רב"]

def words : List String := paragraph11 ++ paragraph12
abbrev consistent (rent lossOnRenter : Bool) := !(rent && lossOnRenter)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 4).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav» then decide ((words.drop 39).take 3 = ["אמר", "רב", "אגרא"]) else
  if p = «rav-assi» then decide ((words.drop 47).take 2 = ["ורב", "אסי"]) else
  false

theorem textualCase (b r s : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 32).take 6 = ["כיון", "דשפירא", "איסקריא", "טפי", "אגרא", "טפי"]) ∧
    (r ≤ s → b + r ≤ b + s) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r l : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 50).take 8 = ["אי", "אגרא", "לא", "פגרא", "אי", "פגרא", "לא", "אגרא"]) ∧
    (consistent true true = false ∧ (consistent r l = false ↔ r = true ∧ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases l <;> decide

end Talmud.RentAndLossOfTheBoat
