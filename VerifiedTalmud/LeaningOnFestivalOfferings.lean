import VerifiedTalmud.Catalog
/-! 19a:11. The first flag marks Beit Hillel’s view, the second a burnt-offering. Beit Shammai, the first flag false, allow peace-offerings but not burnt-offerings. The schools are not catalog persons. The first flag marks Beit Hillel’s view and the second the Festival; on other days both schools allow placing hands. Beit Shammai forbid it on a Festival. -/
namespace Talmud.LeaningOnFestivalOfferings
open Catalog

def words : List String := ["מתני׳", "ב\"ש", "אומרים", "מביאין", "שלמים", "ואין", "סומכין", "עליהן", "אבל", "לא", "עולות", "ובית", "הלל", "אומרים", "מביאין", "שלמים", "ועולות", "וסומכין", "עליהן:"]

abbrev mayBring (hillelView burnt : Bool) := hillelView || !burnt
abbrev leanAllowed (hillelView festival : Bool) := hillelView || !festival

theorem textualCase (b : Bool) :
    ((words.drop 3).take 8 = ["מביאין", "שלמים", "ואין", "סומכין", "עליהן", "אבל", "לא", "עולות"]) ∧
    (mayBring false true = false ∧ mayBring false false = true ∧ mayBring true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (v : Bool) :
    ((words.drop 11).take 6 = ["ובית", "הלל", "אומרים", "מביאין", "שלמים", "ועולות"]) ∧
    (leanAllowed false true = false ∧ leanAllowed true true = true ∧ leanAllowed v false = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.LeaningOnFestivalOfferings
