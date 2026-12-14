import VerifiedTalmud.Catalog
/-! 25a:18–20. The first flag marks a menstruant rather than a woman suspected of adultery; the second selects Rabbi Yosei, who argues a fortiori from the menstruant. Rav Aḥa and Ravina, who disputed whether the husband may waive his warning, open the passage. The first flag marks a source case that can become permitted; the second marks the same for the target case. The menstruant can become permitted, the suspected wife cannot. -/
namespace Talmud.HusbandTrustedOverHisWife
open Catalog

def paragraph18 : List String := ["פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "קודם", "סתירה", "מחול", "לאחר", "סתירה", "אינו", "מחול", "וחד", "אמר", "לאחר", "סתירה", "נמי", "מחול", "ומסתברא", "כמאן", "דאמר", "אינו", "מחול"]
def paragraph19 : List String := ["ממאי", "מדקא", "מהדרי", "רבנן", "לרבי", "יוסי", "דתניא", "רבי", "יוסי", "אומר", "בעלה", "נאמן", "עליה", "מקל", "וחומר", "ומה", "נדה", "שהיא", "בכרת", "בעלה", "נאמן", "עליה", "סוטה", "שהיא", "בלאו", "לא", "כל", "שכן"]
def paragraph20 : List String := ["אמרו", "לו", "לא", "אם", "אמרת", "בנדה", "שכן", "יש", "לה", "היתר", "תאמר", "בסוטה", "שאין", "לה", "היתר"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev husbandTrusted (niddah yose : Bool) : Bool := niddah || yose
abbrev aFortioriHolds (sourceHasPermit targetHasPermit : Bool) : Bool := !sourceHasPermit || targetHasPermit

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 3).take 1 = ["אחא"]) else
  if p = «ravina-(i)» then decide ((words.drop 4).take 1 = ["ורבינא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 30).take 1 = ["יוסי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 35).take 5 = ["בעלה", "נאמן", "עליה", "מקל", "וחומר"]) ∧
    (husbandTrusted false y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 65).take 3 = ["שאין", "לה", "היתר"]) ∧
    (aFortioriHolds true t = false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.HusbandTrustedOverHisWife
