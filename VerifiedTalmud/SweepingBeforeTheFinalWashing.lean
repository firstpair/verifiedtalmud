import VerifiedTalmud.Catalog
/-! 52b:18–19. Track the risk of water spoiling a remaining olive-sized crumb. Sweeping removes it even without a trained attendant. Removal at the threshold leaves only smaller crumbs. No remaining crumb reaches the protected size. -/
namespace Talmud.SweepingBeforeTheFinalWashing
open Catalog

def paragraph18 : List String := ["ת\"ר", "בש\"א", "מכבדין", "את", "הבית", "ואחר", "כך", "נוטלין", "לידים", "שאם", "אתה", "אומר", "נוטלין", "לידים", "תחלה", "נמצא", "אתה", "מפסיד", "את", "האוכלין", "אבל", "נט\"י", "לב\"ש", "תחלה", "לא", "סבירא", "להו", "מ\"ט", "משום", "פירורין"]
def paragraph19 : List String := ["ובה\"א", "אם", "שמש", "תלמיד", "חכם", "הוא", "נוטל", "פירורין", "שיש", "בהן", "כזית", "ומניח", "פירורין", "שאין", "בהן", "כזית"]

def words : List String := paragraph18 ++ paragraph19
abbrev risk133 (swept trained : Bool) (size olive : Nat) := swept = false ∧ trained = false ∧ olive ≤ size

theorem textualCase (s o : Nat) :
    ((words.drop 2).take 7 = ["מכבדין", "את", "הבית", "ואחר", "כך", "נוטלין", "לידים"] ∧
     (words.drop 15).take 5 = ["נמצא", "אתה", "מפסיד", "את", "האוכלין"]) ∧
    (o ≤ s → risk133 false false s o ∧ ¬ risk133 true false s o) := by
  refine ⟨by decide, ?_⟩
  simp [risk133]

theorem consequence (s o : Nat) :
    ((words.drop 31).take 5 = ["אם", "שמש", "תלמיד", "חכם", "הוא"] ∧
     (words.drop 36).take 10 = ["נוטל", "פירורין", "שיש", "בהן", "כזית", "ומניח", "פירורין", "שאין", "בהן", "כזית"]) ∧
    (¬ risk133 false true s o ∧ (s < o → ¬ risk133 false false s o)) := by
  refine ⟨by decide, ?_⟩
  simp [risk133]

end Talmud.SweepingBeforeTheFinalWashing
