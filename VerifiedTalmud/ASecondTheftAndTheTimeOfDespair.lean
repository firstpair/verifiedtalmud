import VerifiedTalmud.Catalog
/-! 68a:17. Keep Rav Pappa’s clause order. If earlier despair already makes the item the first thief’s, a second theft from him cannot be principal only and his later sale cannot incur the theft-sale penalty. Rav Zevid places despair with the buyer. In this two-stage model the first thief has no title before the sale, yet the buyer can have title by the second theft. -/
namespace Talmud.ASecondTheftAndTheTimeOfDespair
open Catalog

def words : List String := ["אי", "הכי", "קשיא", "רישא", "ומציעתא", "לרב"]
def context68ap16 : List String := ["רב", "פפא", "אמר", "לעולם", "לא", "תיפוך", "סיפא", "ב\"ש", "היא", "דאמרי", "שינוי", "במקומה", "עומד"]
def context68ap18 : List String := ["א\"ר", "זביד", "לעולם", "כולה", "לפני", "יאוש", "והב\"ע", "שנתייאשו", "הבעלים", "בלוקח", "ולא", "נתייאשו", "בגנב", "דה\"ל", "יאוש", "(ושינוי", "רשות)"]
def context68ap11 : List String := ["ותו", "דקתני", "רישא", "גנב", "ובא", "אחר", "וגנבו", "ראשון", "משלם", "תשלומי", "כפל", "והשני", "אין", "משלם", "אלא", "קרן"]
def context68ap10 : List String := ["אלא", "פשיטא", "לאחר", "יאוש", "ואי", "ס\"ד", "יאוש", "קונה", "אמאי", "משלם", "תשלומי", "ד'", "וה'", "דידיה", "הוא", "דזבין"]


def principalOnly (acquiredBefore : Bool) := !acquiredBefore
def salePenalty (acquiredBefore : Bool) := !acquiredBefore
def doublesFromBuyer (beforeSale afterSale : Bool) := beforeSale || afterSale

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 1 = ["לרב"]) else
  if p = «rav-pappa» then decide ((context68ap16.drop 0).take 3 = ["רב", "פפא", "אמר"]) else
  if p = «rav-zevid» then decide ((context68ap18.drop 0).take 2 = ["א\"ר", "זביד"]) else
  false

theorem conflict (early : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-pappa» = true ∧
     (context68ap11.drop 11).take 5 = ["והשני", "אין", "משלם", "אלא", "קרן"] ∧
     (context68ap10.drop 13).take 3 = ["דידיה", "הוא", "דזבין"] ∧
     (words.drop 0).take 6 = ["אי", "הכי", "קשיא", "רישא", "ומציעתא", "לרב"]) ∧
    ((principalOnly early = false ∧ salePenalty early = false) ↔ early = true) := by
  refine ⟨by decide, ?_⟩
  cases early <;> decide

theorem sequence (early late : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-zevid» = true ∧
     (context68ap18.drop 7).take 6 = ["שנתייאשו", "הבעלים", "בלוקח", "ולא", "נתייאשו", "בגנב"] ∧
     (words.drop 2).take 4 = ["קשיא", "רישא", "ומציעתא", "לרב"]) ∧
    ((principalOnly early = true ∧ salePenalty early = true ∧ doublesFromBuyer early late = true) ↔ early = false ∧ late = true) := by
  refine ⟨by decide, ?_⟩
  cases early <;> cases late <;> decide

end Talmud.ASecondTheftAndTheTimeOfDespair
