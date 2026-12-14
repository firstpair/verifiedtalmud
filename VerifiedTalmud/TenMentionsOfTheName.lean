import VerifiedTalmud.Catalog
/-! 39b:9–10. A true flag records the entry of gentiles into the Sanctuary. Three in each of the two confessions, three over the scapegoat and one at the lots. -/
namespace Talmud.TenMentionsOfTheName
open Catalog

def paragraph9 : List String := ["וכיון", "שנכנסו", "עובדי", "כוכבים", "להיכל", "יבשו", "שנאמר", "(נחום", "א,", "ד)", "ופרח", "לבנון", "אומלל", "ועתיד", "הקב\"ה", "להחזירה", "לנו", "שנאמר", "(ישעיהו", "לה,", "ב)", "פרוח", "תפרח", "ותגל", "אף", "גילת", "ורנן", "כבוד", "הלבנון", "נתן", "לה"]
def paragraph10 : List String := ["נתנן", "על", "שני", "השעירים", "תנו", "רבנן", "עשר", "פעמים", "מזכיר", "כהן", "גדול", "את", "השם", "בו", "ביום", "ג'", "בוידוי", "ראשון", "ושלשה", "בוידוי", "שני", "ושלשה", "בשעיר", "המשתלח", "ואחד", "בגורלות"]

def words : List String := paragraph9 ++ paragraph10
abbrev withered (gentilesEntered : Bool) := gentilesEntered

theorem textualCase (e : Bool) :
    ((words.drop 4).take 2 = ["להיכל", "יבשו"]) ∧
    (withered e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a b c d : Nat) :
    ((words.drop 37).take 9 = ["עשר", "פעמים", "מזכיר", "כהן", "גדול", "את", "השם", "בו", "ביום"]) ∧
    (a = 3 → b = 3 → c = 3 → d = 1 → a + b + c + d = 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TenMentionsOfTheName
