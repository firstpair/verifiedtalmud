import VerifiedTalmud.Catalog
/-! 45a:5. Reish Lakish says that here Rabbi taught that the sister of a divorcée is forbidden by Torah law. The first flag marks a divorcée, the second a woman released by ḥalitza. The sister of a ḥalutza is forbidden only by rabbinic decree, so she is never forbidden by Torah law, whatever the first flag says. -/
namespace Talmud.SisterOfTheHalutza
open Catalog

def words : List String := ["לא", "עשה", "בה", "מאמר", "אינה", "צריכה", "אלא", "חליצה", "בלבד", "מאי", "אמרת", "תיבעי", "נמי", "מיאון", "שמא", "יאמרו", "אין", "קידושין", "תופסין", "באחותה", "הכל", "יודעים", "אחות", "חלוצה", "דרבנן", "דאמר", "ריש", "לקיש", "כאן", "שנה", "רבי", "אחות", "גרושה", "מדאורייתא", "אחות", "חלוצה", "מדברי", "סופרים"]

abbrev torahLaw (divorced halutza : Bool) : Bool := divorced && !halutza

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 25).take 3 = ["דאמר", "ריש", "לקיש"]) else
  if p = «rabi» then decide ((words.drop 28).take 3 = ["כאן", "שנה", "רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 31).take 3 = ["אחות", "גרושה", "מדאורייתא"]) ∧
    (torahLaw true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 34).take 4 = ["אחות", "חלוצה", "מדברי", "סופרים"]) ∧
    (torahLaw d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SisterOfTheHalutza
