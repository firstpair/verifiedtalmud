import VerifiedTalmud.Catalog
/-! 130b:3–5. When bequeathing. To anyone. -/
namespace Talmud.FatherBequeathsAtWill
open Catalog

def paragraph3 : List String := ["ויאמר", "לא", "יוכל", "לבכר", "מה", "ת\"ל", "והיה", "ביום", "הנחילו", "את", "בניו"]
def paragraph4 : List String := ["שיכול", "והלא", "דין", "הוא", "ומה", "בכור", "שהורע", "כחו", "שאינו", "נוטל", "בראוי", "כבמוחזק", "אמרה", "תורה", "לא", "יוכל", "לבכר", "פשוט", "שיפה", "כחו", "שנוטל", "בראוי", "כבמוחזק", "לא", "כל", "שכן"]
def paragraph5 : List String := ["ת\"ל", "והיה", "ביום", "הנחילו", "את", "בניו", "התורה", "נתנה", "רשות", "לאב", "להנחיל", "לכל", "מי", "שירצה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev atWill5040 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 5 = ["והיה", "ביום", "הנחילו", "את", "בניו"]) ∧
    (atWill5040 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 43).take 8 = ["התורה", "נתנה", "רשות", "לאב", "להנחיל", "לכל", "מי", "שירצה"]) ∧
    (atWill5040 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatherBequeathsAtWill
