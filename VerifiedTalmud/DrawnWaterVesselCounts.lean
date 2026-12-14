import VerifiedTalmud.Catalog
/-! 12b:4. Fix the total at three logs and restrict attention to the four listed vessel counts. Compare the reported disqualification sets. With total water unchanged, the unique one-vessel increase that leaves the broader set intact but loses the narrower ruling begins at three. -/
namespace Talmud.DrawnWaterVesselCounts
open Catalog

def words : List String := ["דתניא", "שלשת", "לוגין", "מים", "שאובין", "שנפלו", "למים", "בשנים", "ושלשה", "כלים", "ואפי'", "בארבעה", "וחמשה", "כלים", "פוסלים", "את", "המקוה", "יוסף", "בן", "חוני", "אומר", "בשנים", "ושלשה", "כלים", "פוסל", "את", "המקוה", "בארבעה", "וחמשה", "אין", "פוסלין", "את", "המקוה"]

def broad (n : Nat) := 2 ≤ n ∧ n ≤ 5
def narrow (n : Nat) := 2 ≤ n ∧ n ≤ 3

theorem textualCase (n : Nat) :
    ((words.drop 1).take 4 = ["שלשת", "לוגין", "מים", "שאובין"] ∧
     (words.drop 7).take 7 = ["בשנים", "ושלשה", "כלים", "ואפי'", "בארבעה", "וחמשה", "כלים"] ∧
     (words.drop 17).take 4 = ["יוסף", "בן", "חוני", "אומר"]) ∧
    ((broad n ∧ ¬ narrow n) ↔ n = 4 ∨ n = 5) := by
  refine ⟨by decide, ?_⟩
  unfold broad narrow
  omega

theorem consequence (n : Nat) :
    ((words.drop 21).take 12 = ["בשנים", "ושלשה", "כלים", "פוסל", "את", "המקוה", "בארבעה", "וחמשה", "אין", "פוסלין", "את", "המקוה"]) ∧
    ((narrow n ∧ broad (n+1) ∧ ¬ narrow (n+1)) ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold broad narrow
  omega

end Talmud.DrawnWaterVesselCounts
