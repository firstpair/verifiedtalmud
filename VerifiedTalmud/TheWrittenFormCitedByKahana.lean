import VerifiedTalmud.Catalog
/-! 29a:21. The cited token ends in vav. The spelling argument concerns the absence of an additional vav before the he. The fragment gives no patronymic distinguishing the numbered Kahanas. Insert a vav after the fourth letter to display the contrast used in the argument. The longer form is a comparison supplied here. -/
namespace Talmud.TheWrittenFormCitedByKahana
open Catalog

def words : List String := ["ואמר", "רב", "כהנא", "תזבחהו", "כתיב", "אלא", "אי", "אמרת", "בחולין", "אפילו", "לכתחלה", "נמי"]

abbrev written111 := words[3]!.toList

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואמר", "רב", "כהנא", "תזבחהו", "כתיב"]) ∧
    (written111.length = 6 ∧ written111[4]? = some 'ה' ∧ written111[5]? = some 'ו') := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["תזבחהו", "כתיב"] ∧
     (words.drop 5).take 4 = ["אלא", "אי", "אמרת", "בחולין"]) ∧
    (written111.take 4 ++ ['ו'] ++ written111.drop 4 = "תזבחוהו".toList) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheWrittenFormCitedByKahana
