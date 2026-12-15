import VerifiedTalmud.Catalog
/-! 99b:8–9. Fix a hand above ten handbreadths and compare successive integral gaps for contact, keeping free catching separate. Treat each dimension as a minimum in handbreadths, with other domain conditions fixed. -/
namespace Talmud.GutterContactAndPipeDimensions
open Catalog

def paragraph8 : List String := ["תניא", "אידך", "לא", "יעמוד", "אדם", "ברה\"י", "ויגביה", "ידו", "למעלה", "מעשרה", "טפחים", "לפחות", "מג'", "סמוך", "לגג", "ויצרף", "אבל", "קולט", "הוא", "ושותה:"]
def paragraph9 : List String := ["מן", "הצינור", "מ\"מ", "שותה:", "תנא", "אם", "יש", "בצינור", "ד'", "על", "ד'", "אסור", "מפני", "שהוא", "כמוציא", "מרשות", "לרשות:"]

def words : List String := paragraph8 ++ paragraph9
abbrev roofContact (height gap : Nat) := 10 < height ∧ gap < 3
abbrev pipeDomain (width depth : Nat) := 4 ≤ width ∧ 4 ≤ depth

theorem textualCase (g : Nat) :
    ((words.drop 8).take 12 = ["למעלה", "מעשרה", "טפחים", "לפחות", "מג'", "סמוך", "לגג", "ויצרף", "אבל", "קולט", "הוא", "ושותה:"]) ∧
    (roofContact 11 g ∧ ¬ roofContact 11 (g+1) ↔ g = 2) := by
  refine ⟨by decide, ?_⟩
  unfold roofContact
  omega

theorem consequence (w d : Nat) :
    ((words.drop 25).take 12 = ["אם", "יש", "בצינור", "ד'", "על", "ד'", "אסור", "מפני", "שהוא", "כמוציא", "מרשות", "לרשות:"]) ∧
    (¬ pipeDomain w d ∧ pipeDomain (w+1) d ↔ w = 3 ∧ 4 ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold pipeDomain
  omega

end Talmud.GutterContactAndPipeDimensions
