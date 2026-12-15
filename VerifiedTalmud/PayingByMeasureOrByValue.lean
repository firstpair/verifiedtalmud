import VerifiedTalmud.Catalog
/-! 32a:2–3. He pays as at the time of eating, four zuz, since he is no worse than a robber, who pays as at the time of the robbery. If he pays by measure, a se’a for a se’a, he pays the present value, four zuz; by value he would pay one. The flag marks payment by measure. -/
namespace Talmud.PayingByMeasureOrByValue
open Catalog

def paragraph2 : List String := ["איבעיא", "להו", "כשהוא", "משלם", "לפי", "מדה", "משלם", "או", "לפי", "דמים", "משלם", "כל", "היכא", "דמעיקרא", "שויא", "ארבעה", "זוזי", "ולבסוף", "שויא", "זוזא", "לא", "תיבעי", "לך", "דודאי", "כדמעיקרא", "משלם", "לפי", "דמים", "דלא", "גרע", "מגזלן", "דתנן", "כל", "הגזלנין", "משלמין", "כשעת", "הגזלה"]
def paragraph3 : List String := ["כי", "תיבעי", "לך", "דמעיקרא", "שויא", "זוזא", "ולבסוף", "שויא", "ארבעה", "מאי", "לפי", "מדה", "משלם", "דא\"ל", "גריוא", "אכל", "גריוא", "משלם", "או", "דילמא", "לפי", "דמים", "משלם", "בזוזא", "אכל", "בזוזא", "משלם"]

def words : List String := paragraph2 ++ paragraph3
abbrev pays (atEating atPaying : Nat) (byMeasure : Bool) : Nat := bif byMeasure then atPaying else atEating

theorem textualCase (n : Nat) :
    ((words.drop 32).take 5 = ["כל", "הגזלנין", "משלמין", "כשעת", "הגזלה"]) ∧
    (pays 4 n false = 4) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (n : Nat) :
    ((words.drop 51).take 4 = ["גריוא", "אכל", "גריוא", "משלם"]) ∧
    (pays n 4 true = 4 ∧ pays 1 n false = 1) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl, rfl⟩

end Talmud.PayingByMeasureOrByValue
