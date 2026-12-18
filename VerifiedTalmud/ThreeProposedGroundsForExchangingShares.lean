import VerifiedTalmud.Catalog
/-! 53a:3–5. Code only the reason offered for each proposed exception among the sons of Aaron. In order these are substitution in poverty, common material and common handling. These are proposals rejected in the passage. Test each proposed ground separately. The three citations block all three routes to an exception. No assumption about other possible grounds enters the comparison. -/
namespace Talmud.ThreeProposedGroundsForExchangingShares
open Catalog

def paragraph3 : List String := ["יכול", "לא", "יחלקו", "מנחות", "כנגד", "זבחים", "שלא", "קמו", "תחתיהם", "בדלות", "אבל", "יחלקו", "מנחות", "כנגד", "עופות", "שהרי", "קמו", "תחתיהן", "בדלות", "ת\"ל", "(ויקרא", "ז,", "ט)", "וכל", "נעשה", "במרחשת", "לכל", "בני", "אהרן", "תהיה"]
def paragraph4 : List String := ["יכול", "לא", "יחלקו", "מנחות", "כנגד", "עופות", "שהללו", "מיני", "דמים", "והללו", "מיני", "קמחים", "אבל", "יחלקו", "עופות", "כנגד", "זבחים", "שהללו", "והללו", "מיני", "דמים", "ת\"ל", "(ויקרא", "ז,", "ט)", "על", "מחבת"]
def paragraph5 : List String := ["יכול", "לא", "יחלקו", "עופות", "כנגד", "זבחים", "שהללו", "מעשיהם", "ביד", "והללו", "מעשיהם", "בכלי", "אבל", "יחלקו", "מנחות", "כנגד", "מנחות", "שהללו", "והללו", "מעשיהם", "ביד", "ת\"ל", "(ויקרא", "ז,", "י)", "וכל", "מנחה", "בלולה", "בשמן", "לכל", "בני", "אהרן"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev anyGround1917 (substitute material procedure : Bool) := substitute || material || procedure

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 27).take 3 = ["בני", "אהרן", "תהיה"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 15).take 4 = ["שהרי", "קמו", "תחתיהן", "בדלות"] ∧
     (words.drop 47).take 4 = ["שהללו", "והללו", "מיני", "דמים"] ∧
     (words.drop 74).take 4 = ["שהללו", "והללו", "מעשיהם", "ביד"]) ∧
    ((anyGround1917 a false false = true ∧ anyGround1917 false b false = true ∧ anyGround1917 false false c = true) ↔ a = true ∧ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (a b c : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 23).take 3 = ["וכל", "נעשה", "במרחשת"] ∧
     (words.drop 55).take 2 = ["על", "מחבת"] ∧
     (words.drop 82).take 4 = ["וכל", "מנחה", "בלולה", "בשמן"]) ∧
    ((anyGround1917 a false false = false ∧ anyGround1917 false b false = false ∧ anyGround1917 false false c = false) ↔ anyGround1917 a b c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.ThreeProposedGroundsForExchangingShares
