import VerifiedTalmud.Catalog
/-! 53b:2–3. Rabbi Zeira (rav-zera, the catalog’s entry for רבי זירא) asks about taking possession of one field to acquire it, the boundary and the other field; it remains unresolved (teiku). The flag marks possession taken through the boundary itself. Rabbi Elazar (the Amora rabbi-elazar-b-pedat, beside Rabbi Zeira) asks about taking possession of the boundary to acquire both fields, like a halter; it too remains unresolved. The flag marks possession through the boundary. -/
namespace Talmud.BoundaryBetweenTwoFields
open Catalog

def paragraph2 : List String := ["בעי", "רבי", "זירא", "החזיק", "באחת", "מהן", "לקנות", "אותה", "ואת", "המצר", "ואת", "חברתה", "מהו", "מי", "אמרינן", "מצר", "דארעא", "חד", "הוא", "וקני", "או", "דלמא", "האי", "לחודיה", "קאי", "והאי", "לחודיה", "קאי", "תיקו"]
def paragraph3 : List String := ["בעי", "רבי", "אלעזר", "החזיק", "במצר", "לקנות", "שתיהן", "מהו", "מי", "אמרינן", "האי", "מצר", "אפסרא", "דארעא", "הוא", "וקני", "או", "דלמא", "האי", "לחודיה", "קאי", "והאי", "לחודיה", "קאי", "תיקו"]

def words : List String := paragraph2 ++ paragraph3
abbrev asksAbout (p : Person) (viaBoundary : Bool) : Bool := (decide (p = «rav-zera») && !viaBoundary) || (decide (p = «rabbi-elazar-b-pedat») && viaBoundary)
abbrev resolved (dilemma : Bool) : Bool := !dilemma

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["רבי", "זירא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 30).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 13 = ["בעי", "רבי", "זירא", "החזיק", "באחת", "מהן", "לקנות", "אותה", "ואת", "המצר", "ואת", "חברתה", "מהו"]) ∧
    (asksAbout «rav-zera» b = !b ∧ resolved true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 29).take 8 = ["בעי", "רבי", "אלעזר", "החזיק", "במצר", "לקנות", "שתיהן", "מהו"]) ∧
    (asksAbout «rabbi-elazar-b-pedat» b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BoundaryBetweenTwoFields
