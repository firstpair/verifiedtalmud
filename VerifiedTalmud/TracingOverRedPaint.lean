import VerifiedTalmud.Catalog
/-! 19a:10–11. The tracing over the paint does not count as their signature on a document. The flags mark the Shabbat context and a practical ruling for a document. For Shabbat the upper writing counts as writing, but an analogy does not justify a practical ruling for documents. -/
namespace Talmud.TracingOverRedPaint
open Catalog

def paragraph10 : List String := ["בעא", "מיניה", "ריש", "לקיש", "מר'", "יוחנן", "עדים", "שאין", "יודעים", "לחתום", "מהו", "שיכתבו", "להם", "בסיקרא", "ויחתמו", "כתב", "עליון", "כתב", "או", "אינו", "כתב", "א\"ל", "אינו", "כתב"]
def paragraph11 : List String := ["א\"ל", "והלא", "לימדתנו", "רבינו", "כתב", "עליון", "כתב", "לענין", "שבת", "א\"ל", "וכי", "מפני", "שאנו", "מדמין", "נעשה", "מעשה"]

def words : List String := paragraph10 ++ paragraph11
abbrev upperCounts (forShabbat practicalRuling : Bool) : Bool := forShabbat && !practicalRuling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  false

theorem textualCase (p s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 6 = ["כתב", "עליון", "כתב", "או", "אינו", "כתב"]) ∧
    (upperCounts false p = false ∧ upperCounts s true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence (s p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 34).take 6 = ["וכי", "מפני", "שאנו", "מדמין", "נעשה", "מעשה"]) ∧
    (upperCounts true false = true ∧ (upperCounts s p = true ↔ s = true ∧ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.TracingOverRedPaint
