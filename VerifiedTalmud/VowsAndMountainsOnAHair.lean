import VerifiedTalmud.Catalog
/-! 10a:4–5. The floating image denotes no stated support, while the hair supplies a small textual basis. Use ample for the third group that the Mishnah calls bodies of Torah. The middle class has sparse text despite many laws. -/
namespace Talmud.VowsAndMountainsOnAHair
open Catalog

def paragraph4 : List String := ["מתני׳", "היתר", "נדרים", "פורחין", "באויר", "ואין", "להם", "על", "מה", "שיסמכו"]
def paragraph5 : List String := ["הלכות", "שבת", "חגיגות", "והמעילות", "הרי", "הם", "כהררים", "התלוין", "בשערה", "שהן", "מקרא", "מועט", "והלכות", "מרובות", "הדינין", "והעבודות", "הטהרות", "והטמאות", "ועריות", "יש", "להן", "על", "מה", "שיסמכו", "והן", "הן", "גופי", "תורה:"]

def words : List String := paragraph4 ++ paragraph5
inductive Support where | floating | hair | foundation deriving DecidableEq
open Support
abbrev hasText (s : Support) := s ≠ floating
abbrev ample (s : Support) := s = foundation

theorem textualCase  :
    ((words.drop 1).take 9 = ["היתר", "נדרים", "פורחין", "באויר", "ואין", "להם", "על", "מה", "שיסמכו"] ∧
     (words.drop 10).take 9 = ["הלכות", "שבת", "חגיגות", "והמעילות", "הרי", "הם", "כהררים", "התלוין", "בשערה"]) ∧
    (¬ hasText floating ∧ hasText hair) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Support) :
    ((words.drop 19).take 5 = ["שהן", "מקרא", "מועט", "והלכות", "מרובות"] ∧
     (words.drop 29).take 9 = ["יש", "להן", "על", "מה", "שיסמכו", "והן", "הן", "גופי", "תורה:"]) ∧
    ((hasText s ∧ ¬ ample s) ↔ s = hair) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.VowsAndMountainsOnAHair
