import VerifiedTalmud.Catalog
/-! 55a:8. An explanation of the verse. From the wilderness to Mattana, Nahaliel, Bamot. -/
namespace Talmud.MattanaNahalielBamot
open Catalog

def words : List String := ["אמר", "ליה", "לא", "תיתיב", "אכרעך", "עד", "דאמרת", "לי", "פירושא", "דהדין", "מילתא", "מאי", "דכתיב", "(במדבר", "כא,", "יח)", "וממדבר", "מתנה", "וממתנה", "נחליאל", "ומנחליאל", "במות"]

abbrev stations3020 : List String := ["wilderness","Mattana","Nahaliel","Bamot"]

theorem textualCase  :
    ((words.drop 2).take 9 = ["לא", "תיתיב", "אכרעך", "עד", "דאמרת", "לי", "פירושא", "דהדין", "מילתא"]) ∧
    (stations3020.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 6 = ["וממדבר", "מתנה", "וממתנה", "נחליאל", "ומנחליאל", "במות"]) ∧
    (stations3020.head? = some "wilderness") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MattanaNahalielBamot
