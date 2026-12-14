import VerifiedTalmud.Catalog
/-! 151b:15. Read forty as the first excluded age in this historical account of recovery after tears. Compare ages in completed years under the same reading of Shmuel. -/
namespace Talmud.ShmuelTearsBoundary
open Catalog

def words : List String := ["(קהלת", "יב,", "ב)", "עד", "אשר", "לא", "תחשך", "השמש", "והאור", "זו", "פדחת", "והחוטם", "והירח", "זו", "נשמה", "והכוכבים", "אלו", "הלסתות", "ושבו", "העבים", "אחר", "הגשם", "זו", "מאור", "עיניו", "של", "אדם", "שהולך", "אחר", "הבכי", "אמר", "שמואל", "האי", "דמעתא", "עד", "ארבעין", "שנין", "הדרא", "מכאן", "ואילך", "לא", "הדרא"]

def returnsAt (age : Nat) : Prop := age < 40

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 31).take 1 = ["שמואל"]) else
  false

theorem textualCase (a : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 30).take 8 = ["אמר", "שמואל", "האי", "דמעתא", "עד", "ארבעין", "שנין", "הדרא"]) ∧
    (returnsAt a ∧ ¬ returnsAt (a+1) ↔ a = 39) := by
  refine ⟨by decide, ?_⟩
  unfold returnsAt
  omega

theorem consequence (a n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 38).take 4 = ["מכאן", "ואילך", "לא", "הדרא"]) ∧
    (returnsAt a ∧ ¬ returnsAt (a+n) ↔ a < 40 ∧ 40-a ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold returnsAt
  omega

end Talmud.ShmuelTearsBoundary
