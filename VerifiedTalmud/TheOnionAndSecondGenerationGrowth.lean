import VerifiedTalmud.Catalog
/-! 60a:1–2. In the onion example retain the original bulb. Apply the proposed excess-growth release only in the later generation under discussion. This deliberately separates it from the statement about first-generation teruma growth. The objection concerns tevel whose seed persists. For the reply compare the permitted increment to the old quantity, including equality and the first whole unit beyond it. -/
namespace Talmud.TheOnionAndSecondGenerationGrowth
open Catalog

def paragraph1 : List String := ["היתר", "מעלין", "את", "האיסור", "והתנן", "גידולי", "תרומה", "תרומה", "בגידולי", "גידולין", "קאמרינן", "הא", "נמי", "תנינא", "גידולי", "גידולין", "חולין", "הא", "קמ\"ל", "אפילו", "בדבר", "שאין", "זרעו", "כלה"]
def paragraph2 : List String := ["והתנן", "הטבל", "גידוליו", "מותרין", "בדבר", "שזרעו", "כלה", "אבל", "דבר", "שאין", "זרעו", "כלה", "גידולי", "גידולין", "אסורין", "רבויא", "דרבו", "גידולין", "על", "עיקרו", "מותר", "קא", "משמע", "לן:"]

def words : List String := paragraph1 ++ paragraph2
def context59bp4 : List String := ["גופא", "א\"ר", "חנינא", "תירתאה", "א\"ר", "ינאי", "בצל", "של", "תרומה", "שנטעו", "ורבו", "גידוליו", "על", "עיקרו", "מותר", "למימרא", "דגידולי"]
def originalReleased (later : Bool) (added original : Nat) :=
  later = true ∧ original < added

theorem textualCase (a b : Nat) :
    ((words.drop 5).take 3 = ["גידולי", "תרומה", "תרומה"] ∧
     (words.drop 8).take 3 = ["בגידולי", "גידולין", "קאמרינן"] ∧
     (words.drop 19).take 5 = ["אפילו", "בדבר", "שאין", "זרעו", "כלה"]) ∧
    (((context59bp4.drop 6).take 9 = ["בצל", "של", "תרומה", "שנטעו", "ורבו", "גידוליו", "על", "עיקרו", "מותר"]) ∧ (¬ originalReleased false a b ∧ (originalReleased true a b ↔ b < a))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [originalReleased]

theorem consequence (n : Nat) :
    ((words.drop 36).take 3 = ["גידולי", "גידולין", "אסורין"] ∧
     (words.drop 40).take 4 = ["דרבו", "גידולין", "על", "עיקרו"]) ∧
    (((context59bp4.drop 6).take 9 = ["בצל", "של", "תרומה", "שנטעו", "ורבו", "גידוליו", "על", "עיקרו", "מותר"]) ∧ (¬ originalReleased true n n ∧ originalReleased true (n+1) n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [originalReleased]

end Talmud.TheOnionAndSecondGenerationGrowth
