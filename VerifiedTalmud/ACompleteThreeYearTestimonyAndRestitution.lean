import VerifiedTalmud.Catalog
/-! 56a:10. Treat the full amount as a joint payment by the pair covering all three years. The text here supplies no internal allocation. The aggregate determines the remaining contribution. The separate pairs introduced at the end are outside this calculation. -/
namespace Talmud.ACompleteThreeYearTestimonyAndRestitution
open Catalog

def words : List String := ["מתני׳", "היו", "שנים", "מעידין", "אותו", "שאכלה", "שלש", "שנים", "ונמצאו", "זוממים", "משלמין", "לו", "את", "הכל", "שנים", "בראשונה", "שנים", "בשניה", "ושנים", "בשלישית"]

abbrev full74 (value a b : Nat) := a + b = value

theorem textualCase (v a b : Nat) :
    ((words.drop 1).take 13 = ["היו", "שנים", "מעידין", "אותו", "שאכלה", "שלש", "שנים", "ונמצאו", "זוממים", "משלמין", "לו", "את", "הכל"]) ∧
    (0 < v → full74 v a b → ¬ (a = v ∧ b = v)) := by
  refine ⟨by decide, ?_⟩
  unfold full74
  omega

theorem consequence (v a b c : Nat) :
    ((words.drop 10).take 4 = ["משלמין", "לו", "את", "הכל"] ∧
     (words.drop 14).take 6 = ["שנים", "בראשונה", "שנים", "בשניה", "ושנים", "בשלישית"]) ∧
    (full74 v a b → full74 v a c → b = c ∧ b = v - a) := by
  refine ⟨by decide, ?_⟩
  unfold full74
  omega

end Talmud.ACompleteThreeYearTestimonyAndRestitution
