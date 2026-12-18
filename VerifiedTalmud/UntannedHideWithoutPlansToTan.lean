import VerifiedTalmud.Catalog
import VerifiedTalmud.AmuletMeasure
/-! 79a:4. Continue Rava’s questions to Rav Nahman at 79a:3. Measure each amount against the hide needed for an amulet. The last answer retains that threshold even without plans to tan. The wool analogy motivates a common measure before and after processing. Apply the final answer separately to include the case without intent. -/
namespace Talmud.UntannedHideWithoutPlansToTan
open Catalog

def words : List String := ["ומנא", "תימרא", "כדתנן", "המלבן", "והמנפץ", "והצובע", "והטווה", "שיעורו", "כמלא", "רוחב", "הסיט", "כפול", "והאורג", "ב'", "חוטין", "שיעורו", "כמלא", "רוחב", "הסיט", "(כפול)", "אלמא", "כיון", "דלטוייה", "קאי", "שיעורא", "כטווי", "ה\"נ", "כיון", "דלעבדו", "קאי", "שיעורו", "כמעובד", "ושלא", "לעבדו", "בכמה", "אמר", "ליה", "לא", "שנא"]

abbrev extended1725 (c t i raw u : Nat) := Talmud.AmuletMeasure.sized «rav-nachman-b-yaakov» c t i u ∧ u ≤ raw
def inPassage (p : Person) : Bool := [«rava»,«rav-nachman-b-yaakov»].contains p

theorem textualCase (c t i r u : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 32).take 7 = ["ושלא", "לעבדו", "בכמה", "אמר", "ליה", "לא", "שנא"]) ∧
    (extended1725 c t i r u ↔ u ≤ c ∧ u ≤ t ∧ u ≤ i ∧ u ≤ r) := by
  refine ⟨by decide, ?_⟩
  simp [extended1725, Talmud.AmuletMeasure.sized, and_assoc]

theorem consequence (n u : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 21).take 5 = ["כיון", "דלטוייה", "קאי", "שיעורא", "כטווי"] ∧
     (words.drop 27).take 5 = ["כיון", "דלעבדו", "קאי", "שיעורו", "כמעובד"]) ∧
    (extended1725 n n n n u ↔ u ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [extended1725, Talmud.AmuletMeasure.sized]

end Talmud.UntannedHideWithoutPlansToTan
