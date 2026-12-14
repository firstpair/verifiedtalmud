import VerifiedTalmud.Catalog
/-! 23a:10–11. The flags say it was immersed, the sun has set, and sunset is required. The mishna requires immersion but not sunset, so the vessel is pure at once. View 0 is Rabbi Eliezer, who immerses it at once (one step); view 1 is Rabbi Yehoshua, who first renders it impure and then immerses it (two steps). Rabbi Eliezer is written abbreviated and is not linked. -/
namespace Talmud.ImmersionWithoutSunsetForTheTube
open Catalog

def paragraph10 : List String := ["טבילה", "אין", "הערב", "שמש", "לא"]
def paragraph11 : List String := ["מתני'", "דלא", "כר\"א", "דתנן", "שפופרת", "שחתכה", "לחטאת", "ר\"א", "אומר", "יטבול", "מיד", "ר'", "יהושע", "אומר", "יטמא", "ואחר", "כך", "יטבול", "והוינן", "בה", "דחתכה", "מאן", "אילימא", "דחתכה", "חבר", "למה", "לי", "טבילה", "ואלא", "דחתכה", "עם", "הארץ", "בהא", "לימא", "ר'", "יהושע", "יטמא", "ויטבול", "הא", "טמא", "וקאי"]

def words : List String := paragraph10 ++ paragraph11
abbrev pureAfter (immersed sunsetPassed sunsetRequired : Bool) : Bool := immersed && (sunsetPassed || !sunsetRequired)
abbrev steps (view : Nat) : Nat := if view = 0 then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 16).take 4 = ["ר'", "יהושע", "אומר", "יטמא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 5 = ["טבילה", "אין", "הערב", "שמש", "לא"]) ∧
    (pureAfter true false false = true ∧ pureAfter true false true = false ∧ pureAfter false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 19).take 4 = ["יטמא", "ואחר", "כך", "יטבול"]) ∧
    (steps 0 = 1 ∧ steps 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImmersionWithoutSunsetForTheTube
