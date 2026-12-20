import VerifiedTalmud.Catalog
/-! 28a:13, 28a:14–15, 28a:16. With the two speculative concerns put aside, only the remaining bond with the first sister is at issue. No independent impediment is assumed. Model the two rejected proposals separately. Fear of imitation blocks only the two-brother case. Demanding a visible contrast blocks only the one-brother case. Track the woman with the lesser prohibition and her sister as separate subjects. A rule applying only to the former does not settle the sister’s case unless its scope is extended. -/
namespace Talmud.TwoReasonsToRepeatTheSistersCase
open Catalog

def paragraph13 : List String := ["היתה", "אחת", "מהם", "כו':", "הא", "תנינא", "חדא", "זימנא", "אחותה", "כשהיא", "יבמתה", "או", "חולצת", "או", "מתייבמת"]
def paragraph14 : List String := ["צריכא", "דאי", "אשמועינן", "התם", "משום", "דליכא", "למיגזר", "משום", "שני", "אבל", "הכא", "דאיכא", "למיגזר", "משום", "שני", "אימא", "לא"]
def paragraph15 : List String := ["ואי", "אשמועינן", "הכא", "משום", "דאיכא", "שני", "דקא", "מוכח", "אבל", "התם", "דליכא", "שני", "אימא", "לא", "צריכא:"]
def paragraph16 : List String := ["איסור", "מצוה", "כו':", "הא", "נמי", "תנינא"]
def context20ap11 : List String := ["אחותה", "שהיא", "יבמתה:", "אחותה", "דמאן", "אילימא", "דאיסור", "מצוה", "כיון", "דמדאורייתא", "רמיא", "קמיה", "פגע", "באחות", "זקוקתו", "אלא", "אחותה", "דאיסור", "ערוה:"]
def context28bp1 : List String := ["איסור", "מצוה", "ואיסור", "קדושה", "חולצת", "ולא", "מתייבמת", "התם", "איסור", "מצוה", "לחודה", "הכא", "איסור", "מצוה", "ואחותה"]
def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16

def permit (bond second fear needSign : Bool) :=
  !bond && !(second && fear) && !(!second && needSign)

theorem whichBond (b s : Bool) :
    ((context20ap11.drop 15).take 4 = ["אלא", "אחותה", "דאיסור", "ערוה:"] ∧
     (words.drop 8).take 7 = ["אחותה", "כשהיא", "יבמתה", "או", "חולצת", "או", "מתייבמת"]) ∧
    (permit b s false false = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem oppositeReasons (s : Bool) :
    ((words.drop 26).take 4 = ["דאיכא", "למיגזר", "משום", "שני"] ∧
     (words.drop 35).take 5 = ["משום", "דאיכא", "שני", "דקא", "מוכח"]) ∧
    (permit false s true false ≠ permit false s false true ∧ permit false s false false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem theNextRepetition (direct includesSister : Bool) :
    ((context28bp1.drop 7).take 8 = ["התם", "איסור", "מצוה", "לחודה", "הכא", "איסור", "מצוה", "ואחותה"] ∧
     (words.drop 47).take 6 = ["איסור", "מצוה", "כו':", "הא", "נמי", "תנינא"]) ∧
    ((direct || includesSister) ≠ direct ↔ direct = false ∧ includesSister = true) := by
  refine ⟨by decide, ?_⟩
  cases direct <;> cases includesSister <;> decide

end Talmud.TwoReasonsToRepeatTheSistersCase
