import VerifiedTalmud.Catalog
/-! 29b:10. Use the festival case and the ordinary basket and tub arrangements in the aligned text. Compare the positive lists only. Absence from a list makes no ruling about an unmentioned combination. -/
namespace Talmud.FestivalTransportOfJugsAndStraw
open Catalog

def words : List String := ["מתני׳", "המביא", "כדי", "יין", "ממקום", "למקום", "לא", "יביאם", "בסל", "ובקופה", "אבל", "מביא", "הוא", "על", "כתפו", "או", "לפניו", "וכן", "המוליך", "את", "התבן", "לא", "יפשיל", "את", "הקופה", "לאחוריו", "אבל", "מביאה", "הוא", "בידו", "ומתחילין"]

inductive Load where | wine | straw deriving DecidableEq
inductive Route where | basket | tub | shoulder | front | back | hand deriving DecidableEq
abbrev listed (l : Load) (r : Route) := match l with | .wine => r = Route.shoulder ∨ r = Route.front | .straw => r = Route.hand

theorem textualCase  :
    ((words.drop 6).take 4 = ["לא", "יביאם", "בסל", "ובקופה"] ∧
     (words.drop 10).take 7 = ["אבל", "מביא", "הוא", "על", "כתפו", "או", "לפניו"]) ∧
    (¬ listed .wine .basket ∧ ¬ listed .wine .tub ∧ listed .wine .shoulder ∧ listed .wine .front) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Route) :
    ((words.drop 21).take 9 = ["לא", "יפשיל", "את", "הקופה", "לאחוריו", "אבל", "מביאה", "הוא", "בידו"]) ∧
    ((listed .straw r ∧ ¬ listed .wine r) ↔ r = Route.hand) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FestivalTransportOfJugsAndStraw
