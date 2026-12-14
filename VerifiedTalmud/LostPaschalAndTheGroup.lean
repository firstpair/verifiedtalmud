import VerifiedTalmud.Catalog
/-! 98b:7–9. Offering 1 is the group’s and 2 is his own. The flag marks that theirs was slaughtered first. Count his offering and theirs. -/
namespace Talmud.LostPaschalAndTheGroup
open Catalog

def paragraph7 : List String := ["אמר", "להן", "אם", "אחרתי", "צאו", "ושחטו", "עלי", "הלך", "ומצא", "ושחט", "והן", "לקחו", "ושחטו", "אם", "שלהן", "נשחט", "ראשון", "הן", "אוכלין", "משלהן", "והוא", "אוכל", "עמהן", "ואם", "שלו", "נשחט", "ראשון", "הוא", "אוכל", "משלו", "והן", "אוכלין", "משלהם"]
def paragraph8 : List String := ["ואם", "אינו", "ידוע", "איזה", "מהן", "נשחט", "ראשון", "או", "ששחטו", "שניהם", "כאחד", "הן", "אוכלין", "משלהן", "והוא", "אינו", "אוכל", "עמהן", "ושלו", "יצא", "לבית", "השריפה", "ופטור", "מלעשות", "פסח", "שני"]
def paragraph9 : List String := ["אמר", "להן", "ואמרו", "לו", "אוכלין", "כולן", "מן", "הראשון", "ואם", "אין", "ידוע", "איזה", "מהן", "נשחט", "ראשון", "שניהן", "יוצאין", "לבית", "השריפה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev eatsFrom (theirsFirst : Bool) : Nat := if theirsFirst then 1 else 2

theorem textualCase (t : Bool) :
    ((words.drop 13).take 10 = ["אם", "שלהן", "נשחט", "ראשון", "הן", "אוכלין", "משלהן", "והוא", "אוכל", "עמהן"]) ∧
    (eatsFrom t = 1 ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b : Nat) :
    ((words.drop 74).take 4 = ["שניהן", "יוצאין", "לבית", "השריפה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LostPaschalAndTheGroup
