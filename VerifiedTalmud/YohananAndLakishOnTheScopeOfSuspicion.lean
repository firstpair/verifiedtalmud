import VerifiedTalmud.Catalog
/-! 5b:4. Use a two-person domain to test the scope objection. An established suspicion in the first case and its absence in the second is the unique counterexample. Hold the first status fixed and vary only the second. The universal conclusion can change precisely when the first status is affirmative. -/
namespace Talmud.YohananAndLakishOnTheScopeOfSuspicion
open Catalog

def words : List String := ["זימנין", "הוו", "יתבי", "קמיה", "דרבי", "יוחנן", "אתא", "כי", "האי", "מעשה", "לקמייהו", "אמר", "ריש", "לקיש", "הוחזקה", "זו", "א\"ל", "רבי", "יוחנן", "אם", "הוחזקה", "זו", "כל", "ישראל", "מי", "הוחזקו", "הדר", "חזיה", "לרבי", "אלעזר", "בישות", "אמר", "ליה", "שמעת", "מילי", "מבר", "נפחא", "ולא", "אמרת", "לי", "משמיה"]

abbrev generalizes (first second : Bool) := first → first ∧ second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 12).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 28).take 2 = ["לרבי", "אלעזר"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 14).take 2 = ["הוחזקה", "זו"] ∧
     (words.drop 19).take 7 = ["אם", "הוחזקה", "זו", "כל", "ישראל", "מי", "הוחזקו"]) ∧
    (¬ generalizes a b ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 19).take 3 = ["אם", "הוחזקה", "זו"] ∧
     (words.drop 22).take 4 = ["כל", "ישראל", "מי", "הוחזקו"]) ∧
    ((a && true) ≠ (a && false) ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.YohananAndLakishOnTheScopeOfSuspicion
