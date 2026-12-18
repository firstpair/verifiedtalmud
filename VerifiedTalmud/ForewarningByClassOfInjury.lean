import VerifiedTalmud.Catalog
/-! 37a:4. Use doubled payment units to represent half damages exactly. The coefficient flag is one for a forewarned class and zero otherwise. Assume the stated rates without additional caps. Compare a forewarned small specimen with an unanticipated large one. Damages may differ. -/
namespace Talmud.ForewarningByClassOfInjury
open Catalog

def words : List String := ["מתני׳", "שור", "שהוא", "מועד", "למינו", "ואינו", "מועד", "לשאינו", "מינו", "מועד", "לאדם", "ואינו", "מועד", "לבהמה", "מועד", "לקטנים", "ואינו", "מועד", "לגדולים", "את", "שהוא", "מועד", "לו", "משלם", "נזק", "שלם", "ואת", "שאינו", "מועד", "לו", "משלם", "חצי", "נזק"]

abbrev payment1926 (known damage : Nat) := (1 + known) * damage

theorem textualCase (d : Nat) :
    ((words.drop 19).take 7 = ["את", "שהוא", "מועד", "לו", "משלם", "נזק", "שלם"] ∧
     (words.drop 26).take 7 = ["ואת", "שאינו", "מועד", "לו", "משלם", "חצי", "נזק"]) ∧
    (payment1926 1 d = payment1926 0 d + d) := by
  refine ⟨by decide, ?_⟩
  unfold payment1926
  omega

theorem consequence (a b : Nat) :
    ((words.drop 14).take 5 = ["מועד", "לקטנים", "ואינו", "מועד", "לגדולים"]) ∧
    (payment1926 1 a = payment1926 0 b ↔ b = 2*a) := by
  refine ⟨by decide, ?_⟩
  unfold payment1926
  omega

end Talmud.ForewarningByClassOfInjury
