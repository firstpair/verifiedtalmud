import VerifiedTalmud.Catalog
/-! 83b:16–17. For the restrictions in the baraita model severance by the existence of an end to the obligation. The disagreement concerns deriving an extra teaching from the word form. Exhibit the same endpoint independently of the interpretive choice. -/
namespace Talmud.FiniteConditionsAndSeverance
open Catalog

def paragraph16 : List String := ["ורבנן", "האי", "כריתות", "מאי", "עבדי", "ליה", "מיבעי", "להו", "לכדתניא", "ה\"ז", "גיטך", "ע\"מ", "שלא", "תשתי", "יין", "ע\"מ", "שלא", "תלכי", "לבית", "אביך", "לעולם", "אין", "זה", "כריתות", "שלשים", "יום", "ה\"ז", "כריתות"]
def paragraph17 : List String := ["ואידך", "מכרת", "כריתות", "נפקא", "ואידך", "כרת", "כריתות", "לא", "דרשי"]

def words : List String := paragraph16 ++ paragraph17
inductive Term where | forever | days (n : Nat) deriving DecidableEq
open Term
abbrev endsBy (t : Term) (d : Nat) := match t with | forever => False | days n => n ≤ d
abbrev severance (t : Term) := ∃ d, endsBy t d

theorem textualCase  :
    ((words.drop 16).take 8 = ["שלא", "תלכי", "לבית", "אביך", "לעולם", "אין", "זה", "כריתות"] ∧
     (words.drop 24).take 4 = ["שלשים", "יום", "ה\"ז", "כריתות"]) ∧
    (¬ severance forever ∧ severance (days 30)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun ⟨_,h⟩ => h, ⟨30, Nat.le_refl _⟩⟩

theorem consequence  :
    ((words.drop 28).take 9 = ["ואידך", "מכרת", "כריתות", "נפקא", "ואידך", "כרת", "כריתות", "לא", "דרשי"]) ∧
    (∃ d, ∀ _usesExtraForm : Bool, endsBy (days 30) d) := by
  refine ⟨by decide, ?_⟩
  exact ⟨30, fun _ => Nat.le_refl _⟩

end Talmud.FiniteConditionsAndSeverance
