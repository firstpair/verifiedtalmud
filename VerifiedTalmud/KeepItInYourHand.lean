import VerifiedTalmud.Catalog
/-! 63b:12–13. The first flag is whether Rabbi Ḥanina’s ruling is accepted. Rav Naḥman assumes nothing else is lacking. The second flag is whether the agency returned to the husband, and here it did not. -/
namespace Talmud.KeepItInYourHand
open Catalog

def paragraph12 : List String := ["ההוא", "גברא", "דשדר", "לה", "גיטא", "לדביתהו", "אזל", "שליחא", "אשכחה", "כי", "יתבה", "וקא", "לישא", "אמר", "לה", "הילך", "גיטך", "אמרה", "ליה", "ליהוי", "בידך", "אמר", "רב", "נחמן", "אם", "איתא", "לדרבי", "חנינא", "עבדי", "בה", "עובדא"]
def paragraph13 : List String := ["אמר", "ליה", "רבא", "ואם", "איתא", "לדר'", "חנינא", "עבדת", "בה", "עובדא", "הא", "לא", "חזרה", "שליחות", "אצל", "הבעל"]

def words : List String := paragraph12 ++ paragraph13
abbrev act (ruleAccepted agencyReturned : Bool) := ruleAccepted && agencyReturned

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 23).take 1 = ["נחמן"]) else
  if p = «rava» then decide ((words.drop 33).take 1 = ["רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 2 = ["ליהוי", "בידך"]) ∧
    (act r true = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 41).take 6 = ["הא", "לא", "חזרה", "שליחות", "אצל", "הבעל"]) ∧
    (act r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.KeepItInYourHand
