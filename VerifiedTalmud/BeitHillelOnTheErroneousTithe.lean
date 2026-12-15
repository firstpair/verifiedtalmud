import VerifiedTalmud.Catalog
/-! 31b:11–12. The flags mark that the animal is the true tenth by count and that it was wrongly called tenth. An animal set aside for a nazirite whose vow was dissolved goes out to pasture: an erroneous consecration is no consecration. Beit Hillel answers that neither the rod nor the mistaken word consecrates; the verse that consecrated the tenth consecrated the ninth and eleventh called tenth. The theorem models the true tenth. -/
namespace Talmud.BeitHillelOnTheErroneousTithe
open Catalog

def paragraph11 : List String := ["אמרו", "ב\"ה", "לב\"ש", "אי", "אתם", "מודים", "בזה", "שהוא", "הקדש", "טעות", "שתצא", "ותרעה", "בעדר", "אמר", "להן", "ב\"ש", "אי", "אתם", "מודים", "במי", "שטעה", "וקרא", "לתשיעי", "עשירי", "ולעשירי", "תשיעי", "ולאחד", "עשר", "עשירי", "שהוא", "מקודש"]
def paragraph12 : List String := ["אמרו", "להם", "ב\"ה", "לא", "השבט", "קידשו", "ומה", "אילו", "טעה", "והניח", "את", "השבט", "על", "שמיני", "ועל", "שנים", "עשר", "שמא", "עשה", "כלום", "אלא", "כתוב", "שקידש", "העשירי", "הוא", "קידש", "התשיעי"]

def words : List String := paragraph11 ++ paragraph12
abbrev consecrated (tenthCounted wronglyCalled : Bool) : Bool := tenthCounted

theorem textualCase (x : Bool) :
    ((words.drop 0).take 7 = ["אמרו", "ב\"ה", "לב\"ש", "אי", "אתם", "מודים", "בזה"]) ∧
    (consecrated false true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (w : Bool) :
    ((words.drop 51).take 7 = ["אלא", "כתוב", "שקידש", "העשירי", "הוא", "קידש", "התשיעי"]) ∧
    (consecrated true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BeitHillelOnTheErroneousTithe
