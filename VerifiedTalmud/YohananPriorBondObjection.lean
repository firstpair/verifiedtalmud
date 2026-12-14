import VerifiedTalmud.Catalog
/-! 9b:14–16. Model only the proposed comparison. The monetary premise alone cannot remove a disanalogy arising from a prior bond in the precedent. When the precedent carries the prior bond, changing the monetary premise no longer changes whether this particular comparison succeeds. -/
namespace Talmud.YohananPriorBondObjection
open Catalog

def paragraph14 : List String := ["ור'", "יוחנן", "האי", "ובעלה", "מאי", "עביד", "ליה", "ההוא", "מיבעי", "ליה", "זו", "נקנית", "בביאה", "ואין", "אמה", "העבריה", "נקנית", "בביאה"]
def paragraph15 : List String := ["ס\"ד", "אמינא", "תיתי", "בק\"ו", "מיבמה", "ומה", "יבמה", "שאין", "נקנית", "בכסף", "נקנית", "בביאה", "זו", "שנקנית", "בכסף", "אינו", "דין", "שנקנית", "בביאה"]
def paragraph16 : List String := ["מה", "ליבמה", "שכן", "זקוקה", "ועומדת", "ס\"ד", "אמינא", "הואיל", "וכתב", "(שמות", "כא,", "י)", "אם", "אחרת", "יקח", "לו", "הקישה", "הכתוב", "לאחרת", "מה", "אחרת", "מיקניא", "בביאה", "אף", "אמה", "העבריה", "מיקניא", "בביאה", "קמ\"ל"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev proposedInference (money priorBond : Bool) := money && !priorBond

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 5 = ["ומה", "יבמה", "שאין", "נקנית", "בכסף"] ∧
     (words.drop 37).take 5 = ["מה", "ליבמה", "שכן", "זקוקה", "ועומדת"]) ∧
    (proposedInference true b = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 3 = ["ההוא", "מיבעי", "ליה"] ∧
     (words.drop 39).take 3 = ["שכן", "זקוקה", "ועומדת"]) ∧
    (proposedInference m true = proposedInference (!m) true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.YohananPriorBondObjection
