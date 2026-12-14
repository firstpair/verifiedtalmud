import VerifiedTalmud.Catalog
/-! 4b:1–3. The first flag measures the ruling against the whole commandment of Shabbat, the rest of which the court upholds; without it the ruling is measured against plowing itself, which it uproots entirely. Rav Yosef answers that there too the court uprooted only part of that law, as explained earlier, so the case is partial on either measure. -/
namespace Talmud.NoPlowingOnShabbat
open Catalog

def paragraph1 : List String := ["בעי", "רב", "יוסף", "אין", "חרישה", "בשבת", "מהו", "מי", "אמרי'", "כיון", "דקא", "מודו", "בכולהו", "מלתא", "כביטול", "מקצת", "וקיום", "מקצת", "דמי", "או", "דלמא", "כיון", "דקא", "עקריין", "ליה", "לחרישה", "כל", "עיקר", "כעקירת", "גוף", "דמי"]
def paragraph2 : List String := ["ת\"ש", "יש", "נדה", "בתורה", "אבל", "הבא", "על", "שומרת", "יום", "כנגד", "יום", "פטור", "ואמאי", "הא", "עקריין", "לשומרת", "יום", "כנגד", "יום", "כל", "עיקר"]
def paragraph3 : List String := ["אמר", "לך", "רב", "יוסף", "שומרת", "יום", "דקאמרין", "כדשנין"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev partialOnly (measuredByCommandment keepsRest uprootsWholeItem : Bool) := if measuredByCommandment then keepsRest else !uprootsWholeItem

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 5 = ["בעי", "רב", "יוסף", "אין", "חרישה"]) else
  false

theorem textualCase (u k : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 14).take 5 = ["כביטול", "מקצת", "וקיום", "מקצת", "דמי"] ∧
     (words.drop 28).take 3 = ["כעקירת", "גוף", "דמי"]) ∧
    (partialOnly true true u = true ∧ partialOnly false k true = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 56).take 4 = ["שומרת", "יום", "דקאמרין", "כדשנין"]) ∧
    (partialOnly false k false = true ∧ partialOnly true true false = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.NoPlowingOnShabbat
