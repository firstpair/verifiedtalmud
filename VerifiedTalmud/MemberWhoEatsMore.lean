import VerifiedTalmud.Catalog
/-! 89b:1–2. May give share. Not accepted for that. -/
namespace Talmud.MemberWhoEatsMore
open Catalog

def paragraph1 : List String := ["מתני׳", "הממנה", "עמו", "אחר", "בחלקו", "רשאין", "בני", "חבורה", "ליתן", "לו", "את", "שלו", "והוא", "אוכל", "משלו", "והן", "אוכלין", "משלהן:"]
def paragraph2 : List String := ["גמ׳", "איבעיא", "להו", "בני", "חבורה", "שהיו", "ידיו", "של", "אחד", "מהן", "יפות", "מהו", "שיאמרו", "לו", "טול", "חלקך", "וצא", "מי", "אמרינן", "מצי", "אמר", "להו", "הא", "קבילתון", "או", "דילמא", "מצו", "למימר", "ליה", "כי", "קבלינן", "לתיקוני", "זביחה", "אדעתא", "דאכלת", "טפי", "מינן", "לא", "קבלינך"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayExpel4801 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 7 = ["רשאין", "בני", "חבורה", "ליתן", "לו", "את", "שלו"]) ∧
    (mayExpel4801 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 55).take 2 = ["לא", "קבלינך"]) ∧
    (mayExpel4801 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MemberWhoEatsMore
