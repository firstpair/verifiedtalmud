import VerifiedTalmud.Catalog
/-! 79b:16–17. A decree is imposed on the public only if most of the public can abide by it. The first flag marks small cattle; the second that most of the public can bear the decree. Small cattle can be brought from abroad, large cattle cannot; so the decree is borne only for small cattle. -/
namespace Talmud.SmallCattleDecreeAndLargeCattle
open Catalog

def paragraph16 : List String := ["תניא", "אידך", "אין", "מגדלין", "בהמה", "דקה", "בארץ", "ישראל", "אבל", "מגדלין", "במדבר", "שביהודה", "ובמדבר", "שבספר", "עכו", "ואף", "על", "פי", "שאמרו", "אין", "מגדלין", "בהמה", "דקה", "אבל", "מגדלין", "בהמה", "גסה", "לפי", "שאין", "גוזרין", "גזרה", "על", "הצבור", "אלא", "אם", "כן", "רוב", "צבור", "יכולין", "לעמוד", "בה"]
def paragraph17 : List String := ["בהמה", "דקה", "אפשר", "להביא", "מחוצה", "לארץ", "בהמה", "גסה", "אי", "אפשר", "להביא", "מחוצה", "לארץ"]

def words : List String := paragraph16 ++ paragraph17
abbrev decreed (smallCattle majorityCanBear : Bool) := smallCattle && majorityCanBear

theorem textualCase (s : Bool) :
    ((words.drop 27).take 14 = ["לפי", "שאין", "גוזרין", "גזרה", "על", "הצבור", "אלא", "אם", "כן", "רוב", "צבור", "יכולין", "לעמוד", "בה"]) ∧
    (decreed s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 41).take 10 = ["בהמה", "דקה", "אפשר", "להביא", "מחוצה", "לארץ", "בהמה", "גסה", "אי", "אפשר"]) ∧
    (decreed s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SmallCattleDecreeAndLargeCattle
