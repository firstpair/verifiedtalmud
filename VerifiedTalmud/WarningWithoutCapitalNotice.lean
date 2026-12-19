import VerifiedTalmud.Catalog
/-! 9a:1. In Rav Ashi’s case only the lesser warning was given. Hold the remaining procedural requirements fixed. A capital proceeding would require the larger court under both rules. For the noncapital charge under comparison, the Rabbis use three judges. Rabbi Yishmael’s rule requires twenty-three even here. -/
namespace Talmud.WarningWithoutCapitalNotice
open Catalog

def words : List String := ["דאתרו", "ביה", "מלקות", "ולא", "אתרו", "ביה", "קטלא"]

def context8bp7 : List String := ["רב", "אשי", "אמר", "כגון"]
def context9ap2 : List String := ["וקמיפלגי", "בפלוגתא", "דרבי", "ישמעאל", "ורבנן", "דתנן", "מכות", "בשלשה", "משום", "רבי", "ישמעאל", "אמרו", "בעשרים", "ושלשה"]
def judges (capital ishmael : Bool) := if capital || ishmael then 23 else 3
def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context8bp7.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context9ap2.drop 8).take 6 = ["משום", "רבי", "ישמעאל", "אמרו", "בעשרים", "ושלשה"]) else
  false

theorem textualCase (opinion : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 7 = ["דאתרו", "ביה", "מלקות", "ולא", "אתרו", "ביה", "קטלא"]) ∧
    (judges true opinion = 23 ∧ judges false opinion = (if opinion then 23 else 3)) := by
  refine ⟨by decide, ?_⟩
  cases opinion <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 3).take 4 = ["ולא", "אתרו", "ביה", "קטלא"]) ∧
    (judges false false = 3 ∧ judges false true = 23) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WarningWithoutCapitalNotice
