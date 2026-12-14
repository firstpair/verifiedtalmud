import VerifiedTalmud.Catalog
/-! 38b:22. The first flag says the walk is on Shabbat, the second that its purpose is to see what work the field needs after Shabbat. Only both together are forbidden. Rabba bar Rav Ḥanin, who cites it, is left unnamed: the catalog has Rabba bar Rav Ḥanan (חנן), not this spelling. The objection to Rabba rests on Shabbat preparation; on a weekday the same walk is plainly permitted. -/
namespace Talmud.WalkingToTheFieldsEndOnShabbat
open Catalog

def words : List String := ["א\"ל", "רבה", "בר", "רב", "חנין", "לאביי", "אי", "הוה", "שמיע", "ליה", "למר", "הא", "דתניא", "לא", "יהלך", "אדם", "לסוף", "שדהו", "לידע", "מה", "היא", "צריכה", "כיוצא", "בו"]

abbrev forbidden (onShabbat forWeekdayNeed : Bool) : Bool := onShabbat && forWeekdayNeed

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 4).take 2 = ["חנין", "לאביי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 13).take 9 = ["לא", "יהלך", "אדם", "לסוף", "שדהו", "לידע", "מה", "היא", "צריכה"]) ∧
    (forbidden true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 5 = ["אי", "הוה", "שמיע", "ליה", "למר"]) ∧
    (forbidden false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WalkingToTheFieldsEndOnShabbat
