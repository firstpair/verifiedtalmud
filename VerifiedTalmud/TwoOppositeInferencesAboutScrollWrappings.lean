import VerifiedTalmud.Catalog
/-! 27a:7–9. Rank Prophets or Writings, a single book of Torah and a full Torah scroll from zero to two. The cloth is the first rank argument. Transfer upward is allowed, downward forbidden. The two extensions agree on every unequal pair. Their divergence on equal rank explains why the baraita cannot decide the proposed exchange of one Torah scroll for another. -/
namespace Talmud.TwoOppositeInferencesAboutScrollWrappings
open Catalog

def paragraph7 : List String := ["ת\"ש", "גוללין", "ס\"ת", "במטפחות", "חומשין", "וחומשין", "במטפחות", "נביאים", "וכתובים", "אבל", "לא", "נביאים", "וכתובים", "במטפחות", "חומשין", "ולא", "חומשין", "במטפחות", "ס\"ת"]
def paragraph8 : List String := ["קתני", "מיהת", "גוללים", "ס\"ת", "במטפחות", "חומשין", "מטפחות", "חומשין", "אין", "מטפחות", "ס\"ת", "לא"]
def paragraph9 : List String := ["אימא", "סיפא", "ולא", "חומשין", "במטפחות", "ס\"ת", "הא", "תורה", "בתורה", "ש\"ד", "אלא", "מהא", "ליכא", "למישמע", "מינה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev wrap1495 (equal : Bool) (cloth scroll : Nat) := cloth < scroll ∨ (equal = true ∧ cloth = scroll)

theorem textualCase (e : Bool) :
    ((words.drop 1).take 8 = ["גוללין", "ס\"ת", "במטפחות", "חומשין", "וחומשין", "במטפחות", "נביאים", "וכתובים"] ∧
     (words.drop 9).take 10 = ["אבל", "לא", "נביאים", "וכתובים", "במטפחות", "חומשין", "ולא", "חומשין", "במטפחות", "ס\"ת"]) ∧
    (wrap1495 e 1 2 ∧ wrap1495 e 0 1 ∧ ¬wrap1495 e 1 0 ∧ ¬wrap1495 e 2 1) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a b : Nat) :
    ((words.drop 25).take 6 = ["מטפחות", "חומשין", "אין", "מטפחות", "ס\"ת", "לא"] ∧
     (words.drop 37).take 9 = ["הא", "תורה", "בתורה", "ש\"ד", "אלא", "מהא", "ליכא", "למישמע", "מינה"]) ∧
    (¬(wrap1495 true a b ↔ wrap1495 false a b) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  simp [wrap1495] <;> omega

end Talmud.TwoOppositeInferencesAboutScrollWrappings
