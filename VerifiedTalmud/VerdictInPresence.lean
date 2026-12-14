import VerifiedTalmud.Catalog
/-! 79b:12–13. The flag records that the verdict can be completed in the presence of the one judged. The ox follows the procedure for its owner, so two cases agree exactly when they agree on presence. -/
namespace Talmud.VerdictInPresence
open Catalog

def paragraph12 : List String := ["א\"ר", "אבהו", "אמר", "שמואל", "הכא", "ברוצח", "שלא", "נגמר", "דינו", "שנתערב", "ברוצחים", "אחרים", "שנגמר", "דינן", "עסקינן", "רבנן", "סברי", "אין", "גומרין", "דינו", "של", "אדם", "אלא", "בפניו", "הלכך", "כולן", "פטורין", "ור'", "יהודה", "מיפטרינהו", "לגמרי", "נמי", "לא", "כיון", "דרוצחין", "נינהו", "הלכך", "כונסין", "אותן", "לכיפה"]
def paragraph13 : List String := ["ריש", "לקיש", "אמר", "באדם", "דכולי", "עלמא", "לא", "פליגי", "דפטירי", "אבל", "הכא", "בשור", "שלא", "נגמר", "דינו", "שנתערב", "בשורים", "אחרים", "שנגמר", "דינן", "קמיפלגי", "רבנן", "סברי", "כמיתת", "בעלים", "כך", "מיתת", "השור", "ואין", "גומרין", "דינו", "של", "שור", "אלא", "בפניו", "הלכך", "כולן", "פטורין", "ור'", "יהודה", "סבר", "כונסין", "אותן", "לכיפה"]

def words : List String := paragraph12 ++ paragraph13
abbrev exempt (verdictInPresence : Bool) := !verdictInPresence

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 1 = ["אבהו"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["שמואל"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 40).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 28).take 1 = ["יהודה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 7 = ["אין", "גומרין", "דינו", "של", "אדם", "אלא", "בפניו"]) ∧
    (exempt p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 63).take 5 = ["כמיתת", "בעלים", "כך", "מיתת", "השור"]) ∧
    (exempt a = exempt b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.VerdictInPresence
