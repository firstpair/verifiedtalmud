import VerifiedTalmud.Catalog
/-! 111a:5–7. In the case of a minor borrowing, the narrative narrows the warning to water in a field, excluding the town and the other beverages. The separate account of spilled water retains the concern under suspicion of sorcery even if the ordinary exemptions apply. This records the narrative’s categories. -/
namespace Talmud.TheLimitsOfTwoReportedConcerns
open Catalog

def paragraph5 : List String := ["ואפילו", "שיילינהו", "קטן", "נמי", "לא", "אמרן", "אלא", "בשדה", "דלא", "שכיחי", "אבל", "בעיר", "דשכיחי", "לית", "לן", "בה", "ואפילו", "בשדה", "נמי", "לא", "אמרן", "אלא", "מיא", "אבל", "חמרא", "ושיכרא", "לית", "לן", "בה"]
def paragraph6 : List String := ["והעובר", "על", "מים", "שפוכין", "לא", "אמרן", "אלא", "דלא", "אפסקינהו", "בעפרא", "ולא", "תף", "בהו", "רוקא", "אבל", "אפסקינהו", "או", "תף", "בהו", "רוקא", "לית", "לן", "בה", "ולא", "אמרן", "אלא", "דלא", "עבר", "עלייהו", "שימשא", "ולא", "עבר", "עלייהו", "שיתין", "ניגרי", "אבל", "עבר", "עלייהו", "שימשא", "ועבר", "עלייהו", "שיתין", "ניגרי", "לית", "לן", "בה", "ולא", "אמרן", "אלא", "דלא", "רכיב", "חמרא", "ולא", "סיים", "מסני", "אבל", "רכיב", "חמרא", "וסיים", "מסני", "לית", "לן", "בה"]
def paragraph7 : List String := ["וה\"מ", "היכא", "דליכא", "למיחש", "לכשפים", "אבל", "היכא", "דאיכא", "למיחש", "לכשפים", "אע\"ג", "דאיכא", "כל", "הני", "חיישינן", "(וההוא)", "גברא", "דרכיב", "חמרא", "וסיים", "מסני", "וגמוד", "מסאניה", "וצוו", "כרעיה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev borrowed303 (field water : Bool) := field && water
abbrev spilled303 (ordinaryException sorcery : Bool) := !ordinaryException || sorcery

theorem textualCase (f w : Bool) :
    ((words.drop 6).take 10 = ["אלא", "בשדה", "דלא", "שכיחי", "אבל", "בעיר", "דשכיחי", "לית", "לן", "בה"] ∧
     (words.drop 21).take 8 = ["אלא", "מיא", "אבל", "חמרא", "ושיכרא", "לית", "לן", "בה"]) ∧
    (borrowed303 f w = true ↔ f = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

theorem consequence (s : Bool) :
    ((words.drop 29).take 4 = ["והעובר", "על", "מים", "שפוכין"] ∧
     (words.drop 97).take 10 = ["אבל", "היכא", "דאיכא", "למיחש", "לכשפים", "אע\"ג", "דאיכא", "כל", "הני", "חיישינן"]) ∧
    (spilled303 true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheLimitsOfTwoReportedConcerns
