import VerifiedTalmud.Catalog
/-! 17a:1. The first flag marks the anonymous mishnayot of Middot, the second that their measurements match one Tanna. The inference holds only for anonymous texts. The second flag marks agreement with the measurements of Rabbi Eliezer ben Yaakov, who is left unnamed: the catalog has two identical entries for him. -/
namespace Talmud.MiddotFollowsTheOneWhoMeasured
open Catalog

def words : List String := ["אלא", "לאו", "שמע", "מינה", "רבי", "אליעזר", "בן", "יעקב", "היא", "שמע", "מינה"]

abbrev attributed (anonymous matchesHisMeasure : Bool) : Bool := anonymous && matchesHisMeasure

theorem textualCase (a : Bool) :
    ((words.drop 0).take 4 = ["אלא", "לאו", "שמע", "מינה"]) ∧
    (attributed a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (m : Bool) :
    ((words.drop 4).take 7 = ["רבי", "אליעזר", "בן", "יעקב", "היא", "שמע", "מינה"]) ∧
    (attributed true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MiddotFollowsTheOneWhoMeasured
