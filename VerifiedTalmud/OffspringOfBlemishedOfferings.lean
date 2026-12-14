import VerifiedTalmud.Catalog
/-! 17b:5–8. The first flag marks a blemished mother or original, the second the extra word “if”. “Male” includes the offspring and substitute of unblemished offerings. From “if a male”, the extra word; without it they would not be. -/
namespace Talmud.OffspringOfBlemishedOfferings
open Catalog

def paragraph5 : List String := ["מנא", "ה\"מ", "דת\"ר", "(ויקרא", "ג,", "א)", "זכר", "לרבות", "את", "הולד"]
def paragraph6 : List String := ["והלא", "דין", "הוא", "ומה", "תמורה", "שאין", "גידולי", "הקדש", "קריבה", "ולד", "שגידולי", "הקדש", "אינו", "דין", "שיקרב"]
def paragraph7 : List String := ["מה", "לתמורה", "שכן", "נוהגת", "בכל", "הקדשים", "תאמר", "בולד", "שאינו", "נוהג", "בכל", "הקדשים", "אינו", "קרב", "הואיל", "ואינו", "נוהג", "בכל", "הקדשים", "ת\"ל", "זכר", "לרבות", "את", "הולד", "נקבה", "לרבות", "התמורה"]
def paragraph8 : List String := ["אין", "לי", "אלא", "תמורת", "תמימין", "וולד", "תמימין", "ולד", "בעלי", "מומין", "ותמורת", "בעלי", "מומין", "מנין", "ת\"ל", "אם", "זכר", "לרבות", "ולד", "בעלי", "מומין", "אם", "נקבה", "לרבות", "תמורת", "בעלי", "מומין"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev included (blemishedParent extraWord : Bool) := !blemishedParent || extraWord

theorem textualCase (e : Bool) :
    ((words.drop 52).take 7 = ["אין", "לי", "אלא", "תמורת", "תמימין", "וולד", "תמימין"]) ∧
    (included false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (b : Bool) :
    ((words.drop 69).take 4 = ["לרבות", "ולד", "בעלי", "מומין"]) ∧
    (included b true = true ∧ included true false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OffspringOfBlemishedOfferings
