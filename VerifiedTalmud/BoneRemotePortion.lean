import VerifiedTalmud.Catalog
/-! 84b:20. Each flag records a full olive-sized quantity in that location. Consider only these two locations and no aggregation of partial amounts. Exchange the roles of the two locations on the same bone. The broader test is invariant. -/
namespace Talmud.BoneRemotePortion
open Catalog

def words : List String := ["איתיביה", "רבי", "יוחנן", "לרבי", "שמעון", "בן", "לקיש", "ועצם", "לא", "תשברו", "בו", "אחד", "עצם", "שיש", "עליו", "כזית", "בשר", "ואחד", "עצם", "שאין", "עליו", "כזית", "בשר", "מאי", "אין", "עליו", "כזית", "בשר", "אילימא", "דאין", "עליו", "כזית", "בשר", "כלל", "אמאי", "יש", "בו", "משום", "שבירת", "העצם", "אלא", "לאו", "הכי", "קאמר", "אחד", "עצם", "שיש", "עליו", "כזית", "בשר", "במקום", "זה", "ואחד", "שאין", "עליו", "כזית", "בשר", "במקום", "זה", "ויש", "עליו", "כזית", "בשר", "במקום", "אחר", "(קשיא", "לרבי", "שמעון", "בן", "לקיש)"]

abbrev enough (here elsewhere : Bool) := here || elsewhere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 1 = ["לקיש"]) else
  false

theorem textualCase (h e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 53).take 12 = ["שאין", "עליו", "כזית", "בשר", "במקום", "זה", "ויש", "עליו", "כזית", "בשר", "במקום", "אחר"]) ∧
    (enough h e ≠ h ↔ h = false ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases e <;> decide

theorem consequence (h e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 11).take 12 = ["אחד", "עצם", "שיש", "עליו", "כזית", "בשר", "ואחד", "עצם", "שאין", "עליו", "כזית", "בשר"]) ∧
    ((enough h e = enough e h ∧ h ≠ e) ↔ (h = true ∧ e = false) ∨ (e = true ∧ h = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases e <;> decide

end Talmud.BoneRemotePortion
