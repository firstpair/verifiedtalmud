import VerifiedTalmud.Catalog
/-! 10b:2. Isolate the three-word heading from the discussion of calculation and sanctification. Model the two possible starts of the following month. The objection asks what work remains for the panel. -/
namespace Talmud.TheQuestionAboutIntercalatingTheMonth
open Catalog

def words : List String := ["עיבור", "החדש", "בשלשה:", "חישוב", "לא", "קתני", "קידוש", "לא", "קתני", "אלא", "עיבור", "לא", "ליקדשא", "וממילא", "לעבר"]

abbrev nextMonth63 (sanctifiedOnThirty : Bool) := if sanctifiedOnThirty then 30 else 31

theorem textualCase  :
    ((words.drop 0).take 11 = ["עיבור", "החדש", "בשלשה:", "חישוב", "לא", "קתני", "קידוש", "לא", "קתני", "אלא", "עיבור"]) ∧
    (words.take 3 = ["עיבור","החדש","בשלשה:"] ∧ "חישוב" ∉ words.take 3 ∧ "קידוש" ∉ words.take 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 11).take 4 = ["לא", "ליקדשא", "וממילא", "לעבר"]) ∧
    (nextMonth63 s = 31 ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheQuestionAboutIntercalatingTheMonth
