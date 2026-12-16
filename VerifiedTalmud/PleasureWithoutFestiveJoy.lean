import VerifiedTalmud.Catalog
/-! 62b:9. Restrict attention to pleasurable things. Joy is the remaining test for inclusion in this mourning decree. Balsam oil supplies the counterexample in the discussion. Treat it as pleasurable without festive joy. -/
namespace Talmud.PleasureWithoutFestiveJoy
open Catalog

def words : List String := ["אלא", "כל", "מידי", "דאית", "ביה", "תענוג", "ואית", "ביה", "שמחה", "גזרו", "רבנן", "אבל", "מידי", "דאית", "ביה", "תענוג", "ולית", "ביה", "שמחה", "לא", "גזרו", "רבנן:"]

abbrev mourning848 (pleasure joy : Bool) := pleasure && joy

theorem textualCase (joy : Bool) :
    ((words.drop 1).take 10 = ["כל", "מידי", "דאית", "ביה", "תענוג", "ואית", "ביה", "שמחה", "גזרו", "רבנן"]) ∧
    (mourning848 true joy = true ↔ joy = true) := by
  refine ⟨by decide, ?_⟩
  cases joy <;> decide

theorem consequence  :
    ((words.drop 11).take 11 = ["אבל", "מידי", "דאית", "ביה", "תענוג", "ולית", "ביה", "שמחה", "לא", "גזרו", "רבנן:"]) ∧
    (mourning848 true false = false ∧ ¬ (∀ j, mourning848 true j = true)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl, fun h => Bool.noConfusion (h false)⟩

end Talmud.PleasureWithoutFestiveJoy
