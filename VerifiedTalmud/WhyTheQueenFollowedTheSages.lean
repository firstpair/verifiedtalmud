import VerifiedTalmud.Catalog
/-! 2b:16–18. Judah cites Queen Helena at Sukkah 2b:15. Following the aligned explanation, suppose the youngest is at least one and successive ages differ by at least one year. Use seven as the sufficient age in this illustration. The argument from the elders’ silence needs a child independent of his mother and a household attentive to the rabbinic duty. Hold the other premises fixed. -/
namespace Talmud.WhyTheQueenFollowedTheSages
open Catalog

def paragraph16 : List String := ["למה", "לי", "למיתני", "ועוד", "כל", "מעשיה", "לא", "עשתה", "אלא", "על", "פי", "חכמים"]
def paragraph17 : List String := ["הכי", "קאמר", "להו", "כי", "תאמרו", "בנים", "קטנים", "היו", "וקטנים", "פטורין", "מן", "הסוכה", "כיון", "דשבעה", "הוו", "אי", "אפשר", "דלא", "הוי", "בהו", "חד", "שאינו", "צריך", "לאמו"]
def paragraph18 : List String := ["וכי", "תימרו", "קטן", "שאינו", "צריך", "לאמו", "מדרבנן", "הוא", "דמיחייב", "ואיהי", "בדרבנן", "לא", "משגחה", "ת\"ש", "ועוד", "כל", "מעשיה", "לא", "עשתה", "אלא", "ע\"פ", "חכמים"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
def context2bp15 : List String := ["אמר", "רבי", "יהודה", "מעשה", "בהילני", "המלכה", "בלוד", "שהיתה", "סוכתה", "גבוהה", "מעשרים", "אמה", "והיו", "זקנים", "נכנסין", "ויוצאין", "לשם", "ולא", "אמרו", "לה", "דבר", "אמרו", "לו", "משם", "ראייה", "אשה", "היתה", "ופטורה", "מן", "הסוכה", "אמר", "להן", "והלא", "שבעה", "בנים", "הוו", "לה", "ועוד", "כל", "מעשיה", "לא", "עשתה", "אלא", "על", "פי", "חכמים"]
abbrev evidence1943 (independent observes : Bool) := independent && observes
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context2bp15.drop 1).take 2 = ["רבי", "יהודה"]) else
  if p = «queen-helena» then decide ((context2bp15.drop 4).take 2 = ["בהילני", "המלכה"]) else
  false

theorem textualCase (a b c d e f g : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «queen-helena» = true ∧
     (words.drop 24).take 12 = ["כיון", "דשבעה", "הוו", "אי", "אפשר", "דלא", "הוי", "בהו", "חד", "שאינו", "צריך", "לאמו"]) ∧
    (1 ≤ a → a < b → b < c → c < d → d < e → e < f → f < g → 7 ≤ g) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «queen-helena» = true ∧
     (words.drop 38).take 7 = ["קטן", "שאינו", "צריך", "לאמו", "מדרבנן", "הוא", "דמיחייב"] ∧
     (words.drop 50).take 8 = ["ועוד", "כל", "מעשיה", "לא", "עשתה", "אלא", "ע\"פ", "חכמים"]) ∧
    (evidence1943 i true ≠ evidence1943 i false ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.WhyTheQueenFollowedTheSages
