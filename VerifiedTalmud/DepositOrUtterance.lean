import VerifiedTalmud.Catalog
/-! 34a:5–7. The first flag marks the shared verb with the oath on a deposit and the second the shared sin offering with the oath of utterance. Each side has one. The five words of the mnemonic are counted one each, against the single feature first offered. -/
namespace Talmud.DepositOrUtterance
open Catalog

def paragraph5 : List String := ["מסתברא", "מפקדון", "הוה", "ליה", "למילף", "שכן", "תחטא", "מתחטא"]
def paragraph6 : List String := ["אדרבה", "מביטוי", "ה\"ל", "למילף", "שכן", "חטאת", "מחטאת"]
def paragraph7 : List String := ["אלא", "מסתברא", "מפקדון", "ה\"ל", "למילף", "שכן", "חטא", "במזיד", "תבעיה", "וכפריה", "ועבריה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev resembles (sharedTerm sameOffering : Bool) := sharedTerm || sameOffering

theorem textualCase (a b : Bool) :
    ((words.drop 5).take 3 = ["שכן", "תחטא", "מתחטא"] ∧
     (words.drop 12).take 3 = ["שכן", "חטאת", "מחטאת"]) ∧
    (resembles true false = resembles false true ∧ (resembles a b = false ↔ (a = false ∧ b = false))) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (sin intent claimed denied past : Nat) :
    ((words.drop 20).take 6 = ["שכן", "חטא", "במזיד", "תבעיה", "וכפריה", "ועבריה"]) ∧
    (sin = 1 → intent = 1 → claimed = 1 → denied = 1 → past = 1 → sin + intent + claimed + denied + past = 5 ∧ 1 < sin + intent + claimed + denied + past) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DepositOrUtterance
