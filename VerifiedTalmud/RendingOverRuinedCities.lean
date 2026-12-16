import VerifiedTalmud.Catalog
/-! 26a:22. Jeremiah gives a collective total without dividing it equally among the towns. Given the setting of ruined Judean cities, the proof appeals to torn clothing among the signs of mourning. -/
namespace Talmud.RendingOverRuinedCities
open Catalog

def words : List String := ["ערי", "יהודה", "מנלן", "דכתיב", "(ירמיהו", "מא,", "ה)", "ויבאו", "אנשים", "משכם", "משילו", "ומשמרון", "שמונים", "איש", "מגולחי", "זקן", "וקרועי", "בגדים", "ומתגודדים", "ומנחה", "ולבונה", "בידם", "להביא", "בית", "ה'", "וגו'"]

abbrev delegation179 (shechem shiloh samaria : Nat) := shechem + shiloh + samaria = 80
abbrev signs179 (ruin torn : Bool) := ruin && torn

theorem textualCase  :
    ((words.drop 0).take 3 = ["ערי", "יהודה", "מנלן"] ∧
     (words.drop 9).take 5 = ["משכם", "משילו", "ומשמרון", "שמונים", "איש"]) ∧
    (∀ a b c, delegation179 a b c → c = 80 - (a + b)) := by
  refine ⟨by decide, ?_⟩
  unfold delegation179; omega

theorem consequence (t : Bool) :
    ((words.drop 14).take 4 = ["מגולחי", "זקן", "וקרועי", "בגדים"]) ∧
    (signs179 true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.RendingOverRuinedCities
