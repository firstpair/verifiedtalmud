import VerifiedTalmud.Catalog
/-! 72b:6–7. The first flag marks Rabbi Eliezer’s view in the cited mishna, the second a husband who later hears the vow. Rabbi Eliezer holds the vows are nullified though the husband has not heard them. The first flag marks a husband who may be busy when he hears, the second that the nullification takes effect when he hears. He speaks now lest he be occupied at that moment. -/
namespace Talmud.NullifiedBeforeHearing
open Catalog

def paragraph6 : List String := ["ת\"ש", "האומר", "לאשתו", "כל", "נדרים", "שתדורי", "עד", "שאבא", "ממקום", "פלוני", "הרי", "הן", "קיימין", "לא", "אמר", "כלום", "הרי", "הן", "מופרין", "רבי", "אליעזר", "אומר", "מופר", "והא", "לא", "שמע"]
def paragraph7 : List String := ["הכא", "נמי", "דאמר", "לכי", "שמענא", "ולמה", "לי", "מן", "השתא", "לכי", "שמע", "ליפר", "לה", "קסבר", "דלמא", "מטרידנא", "ההיא", "שעתא"]

def words : List String := paragraph6 ++ paragraph7
abbrev nullifiedUnheard (eliezerView hearsLater : Bool) : Bool := eliezerView || hearsLater
abbrev nullifyInAdvance (busyLater whenHeard : Bool) : Bool := busyLater && whenHeard

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 19).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 19).take 7 = ["רבי", "אליעזר", "אומר", "מופר", "והא", "לא", "שמע"]) ∧
    (nullifiedUnheard true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 39).take 5 = ["קסבר", "דלמא", "מטרידנא", "ההיא", "שעתא"]) ∧
    (nullifyInAdvance true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.NullifiedBeforeHearing
