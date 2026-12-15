import VerifiedTalmud.Catalog
/-! 73a:1–6. Use positive portions in two offerings for one priest. Concentrating both portions in one conserves quantity but eliminates a share. Apply the same per-offering requirement across the two holiness classes, even for equal portions of the same preparation. -/
namespace Talmud.SeparateSharesEvenForMatchingOfferings
open Catalog

def paragraph1 : List String := ["תלמוד", "לומר", "(ויקרא", "ז,", "ט)", "וכל", "המנחה", "אשר", "תאפה", "בתנור", "לכל", "בני", "אהרן", "תהיה", "איש", "כאחיו"]
def paragraph2 : List String := ["יכול", "לא", "חלקו", "מנחות", "כנגד", "זבחים", "שלא", "קמו", "תחתיהן", "בדלות", "אבל", "יחלקו", "מנחות", "כנגד", "עופות", "שהרי", "קמו", "תחתיהן", "בדלות", "תלמוד", "לומר", "(ויקרא", "ז,", "ט)", "וכל", "נעשה", "במרחשת", "לכל", "בני", "אהרן", "תהיה"]
def paragraph3 : List String := ["יכול", "לא", "יחלקו", "מנחות", "כנגד", "עופות", "שהללו", "מיני", "דמים", "והללו", "מיני", "קמחים", "יחלקו", "עופות", "כנגד", "זבחים", "שהללו", "והללו", "מיני", "דמים", "תלמוד", "לומר", "(ויקרא", "ז,", "ט)", "ועל", "מחבת", "לכל", "בני", "אהרן", "תהיה"]
def paragraph4 : List String := ["יכול", "לא", "יחלקו", "עופות", "כנגד", "זבחים", "שהללו", "עשייתן", "ביד", "והללו", "עשייתן", "בכלי", "אבל", "יחלקו", "מנחות", "כנגד", "מנחות", "שאלו", "ואלו", "עשייתן", "ביד", "תלמוד", "לאמר", "(ויקרא", "ז,", "י)", "וכל", "מנחה", "בלולה", "בשמן", "לכל", "בני", "אהרן", "תהיה"]
def paragraph5 : List String := ["יכול", "לא", "יחלקו", "מחבת", "כנגד", "מרחשת", "ומרחשת", "כנגד", "מחבת", "שזו", "מעשיה", "קשין", "וזו", "מעשיה", "רכין", "אבל", "יחלקו", "מחבת", "כנגד", "מחבת", "ומרחשת", "כנגד", "מרחשת", "תלמוד", "לומר", "(ויקרא", "ז,", "י)", "וחרבה", "לכל", "בני", "אהרן", "תהיה"]
def paragraph6 : List String := ["יכול", "לא", "יחלקו", "בקדשי", "קדשים", "אבל", "יחלקו", "בקדשים", "קלים", "תלמוד", "לומר", "(ויקרא", "ז,", "י)", "איש", "כאחיו", "ואם", "על", "תודה", "כשם", "שאין", "חולקין", "בקדשי", "קדשים", "כך", "אין", "חולקים", "בקדשים", "קלים"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev retainsShares (first second : Nat) := 0 < first ∧ 0 < second
abbrev exchange (a b : Nat) := (a+b, (0 : Nat))

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 12).take 1 = ["אהרן"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «aaron» = true ∧
     (words.drop 10).take 6 = ["לכל", "בני", "אהרן", "תהיה", "איש", "כאחיו"] ∧
     (words.drop 59).take 4 = ["יחלקו", "עופות", "כנגד", "זבחים"] ∧
     (words.drop 90).take 5 = ["אבל", "יחלקו", "מנחות", "כנגד", "מנחות"]) ∧
    (retainsShares a b → (exchange a b).1 + (exchange a b).2 = a+b ∧ ¬ retainsShares (exchange a b).1 (exchange a b).2) := by
  refine ⟨by decide, ?_⟩
  simp [retainsShares]

theorem consequence (a : Nat) :
    (inPassage «aaron» = true ∧
     (words.drop 127).take 8 = ["אבל", "יחלקו", "מחבת", "כנגד", "מחבת", "ומרחשת", "כנגד", "מרחשת"] ∧
     (words.drop 164).take 10 = ["כשם", "שאין", "חולקין", "בקדשי", "קדשים", "כך", "אין", "חולקים", "בקדשים", "קלים"]) ∧
    (0 < a → retainsShares a a ∧ ¬ retainsShares (a+a) 0) := by
  refine ⟨by decide, ?_⟩
  simp [retainsShares]

end Talmud.SeparateSharesEvenForMatchingOfferings
