import VerifiedTalmud.Catalog
/-! 22a:12–13. Let a and b be the periods two opinions require. The lenient view is the shorter one. The flags record that the dead is a parent and that the burial is hastened. The exceptions for the eve of Shabbat or a festival are not modeled. -/
namespace Talmud.LenientViewInMourning
open Catalog

def paragraph12 : List String := ["ואין", "הלכה", "כרשב\"ג", "בטריפות", "והלכה", "כר\"ש", "באבל", "דאמר", "שמואל", "הלכה", "כדברי", "המיקל", "באבל"]
def paragraph13 : List String := ["על", "כל", "המתים", "כולן", "מדחה", "מטתו", "הרי", "זה", "משובח", "על", "אביו", "ועל", "אמו", "הרי", "זה", "מגונה", "היה", "ערב", "שבת", "או", "ערב", "יום", "טוב", "הרי", "זה", "משובח", "שאינו", "עושה", "אלא", "לכבוד", "אביו", "ואמו"]

def words : List String := paragraph12 ++ paragraph13
abbrev praiseworthy (parent hastens : Bool) := parent != hastens

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["שמואל"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 4 = ["הלכה", "כדברי", "המיקל", "באבל"]) ∧
    (min a b ≤ a ∧ min a b ≤ b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 16 = ["על", "כל", "המתים", "כולן", "מדחה", "מטתו", "הרי", "זה", "משובח", "על", "אביו", "ועל", "אמו", "הרי", "זה", "מגונה"]) ∧
    (praiseworthy p h = true ↔ p ≠ h) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases h <;> decide

end Talmud.LenientViewInMourning
