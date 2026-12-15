import VerifiedTalmud.Catalog
/-! 71b:10–11. The variable p is the threads per color. The robe learns “twisted” from the curtain, twenty-four threads in all, which comes to eight for each of three colors. The first flag marks comparing by the absence of gold, the second comparing garment with garment. Learning by the absence of gold points to the curtain, unless one compares garment with garment, which points the other way. -/
namespace Talmud.TwistedThreadsOfTheRobe
open Catalog

def paragraph10 : List String := ["משזר", "שמונה", "מנא", "לן", "דכתיב", "(שמות", "לט,", "כד)", "ויעשו", "על", "שולי", "המעיל", "רמוני", "תכלת", "וארגמן", "ותולעת", "שני", "משזר", "ויליף", "משזר", "משזר", "מפרוכת", "מה", "להלן", "עשרים", "וארבעה", "אף", "כאן", "עשרים", "וארבעה", "דהוה", "כל", "חד", "וחד", "תמני"]
def paragraph11 : List String := ["ונילף", "מחשן", "ואפוד", "מה", "להלן", "עשרים", "ושמונה", "אף", "כאן", "עשרים", "ושמונה", "דנין", "דבר", "שלא", "נאמר", "בו", "זהב", "מדבר", "שלא", "נאמר", "בו", "זהב", "לאפוקי", "חשן", "ואפוד", "שנאמר", "בהן", "זהב", "אדרבה", "דנין", "בגד", "מבגד", "לאפוקי", "פרוכת", "דאהל", "הוא"]

def words : List String := paragraph10 ++ paragraph11
abbrev threads (colors perColor : Nat) : Nat := colors * perColor
abbrev fromCurtain (byGold byGarment : Bool) : Bool := byGold && !byGarment

theorem textualCase (p : Nat) :
    ((words.drop 30).take 5 = ["דהוה", "כל", "חד", "וחד", "תמני"]) ∧
    (p = 8 → threads 3 p = 24) := by
  refine ⟨by decide, ?_⟩
  unfold threads
  omega

theorem consequence (g : Bool) :
    ((words.drop 46).take 11 = ["דנין", "דבר", "שלא", "נאמר", "בו", "זהב", "מדבר", "שלא", "נאמר", "בו", "זהב"]) ∧
    (fromCurtain true g = !g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TwistedThreadsOfTheRobe
