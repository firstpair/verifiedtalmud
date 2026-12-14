import VerifiedTalmud.Catalog
/-! 105b:2. The flags record a destructive act and an intention to repair. Let s be the width of a sit in any unit and d the doubled measure. -/
namespace Talmud.DestructiveActsMeasure
open Catalog

def words : List String := ["מתני׳", "הקורע", "בחמתו", "ועל", "מתו", "וכל", "המקלקלין", "פטורין", "והמקלקל", "ע\"מ", "לתקן", "שיעורו", "כמתקן", "שיעור", "המלבן", "והמנפץ", "והצובע", "והטווה", "כמלא", "רחב", "הסיט", "כפול", "והאורג", "שני", "חוטין", "שיעורו", "כמלא", "הסיט:"]

abbrev liable (destructive toRepair : Bool) := !destructive || toRepair

theorem textualCase (d r : Bool) :
    ((words.drop 5).take 3 = ["וכל", "המקלקלין", "פטורין"]) ∧
    (liable d r = false ↔ d = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

theorem consequence (d s : Nat) :
    ((words.drop 18).take 4 = ["כמלא", "רחב", "הסיט", "כפול"] ∧
     (words.drop 22).take 3 = ["והאורג", "שני", "חוטין"]) ∧
    (d = 2 * s → 0 < s → s < d) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DestructiveActsMeasure
