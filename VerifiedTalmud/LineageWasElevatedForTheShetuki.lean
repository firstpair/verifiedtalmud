import VerifiedTalmud.Catalog
/-! 73a:11–13. The flags mark that the feared case is common and that the Sages raised the standard of lineage. Such licentiousness is not common, so by the fear alone a shetuki would not be barred. The Sages instituted a higher standard for lineage, so the shetuki is barred from a woman of unflawed lineage however rare the feared case. -/
namespace Talmud.LineageWasElevatedForTheShetuki
open Catalog

def paragraph11 : List String := ["ומה", "טעם", "אמרו", "שתוקי", "פסול", "גזירה", "שמא", "ישא", "אחותו", "מאביו", "אלא", "מעתה", "שתוקי", "שתוקית", "לא", "ישא", "שמא", "ישא", "אחותו", "מאביו"]
def paragraph12 : List String := ["כל", "כי", "הני", "מזנו", "ואזלי", "בת", "שתוקית", "לא", "ישא", "שמא", "ישא", "אחותו", "מאביו", "אלא", "לא", "שכיחא", "ה\"נ", "לא", "שכיחא"]
def paragraph13 : List String := ["אלא", "מעלה", "עשו", "ביוחסין"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev barredFromUnflawed (commonCase lineageElevation : Bool) : Bool := commonCase || lineageElevation

theorem textualCase (e : Bool) :
    ((words.drop 20).take 5 = ["כל", "כי", "הני", "מזנו", "ואזלי"]) ∧
    (barredFromUnflawed false false = false ∧ barredFromUnflawed true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (c : Bool) :
    ((words.drop 39).take 4 = ["אלא", "מעלה", "עשו", "ביוחסין"]) ∧
    (barredFromUnflawed c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LineageWasElevatedForTheShetuki
