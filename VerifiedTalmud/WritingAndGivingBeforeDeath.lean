import VerifiedTalmud.Catalog
/-! 13b:3. Assume a direction to write. In the regular case delivery also requires an express direction to give and the sender must still be alive. The exception changes the outcome exactly while the sender lives and the direction to give was omitted. It cannot authorize later delivery after death. -/
namespace Talmud.WritingAndGivingBeforeDeath
open Catalog

def words : List String := ["טעמא", "דמת", "הא", "מחיים", "נותנין", "טעמא", "דאמר", "תנו", "הא", "לא", "אמר", "תנו", "אין", "נותנין", "ושכיב", "מרע", "אע\"ג", "דלא", "אמר", "תנו", "נותנין"]

abbrev deliver169 (alive explicit dying : Bool) := alive && (explicit || dying)

theorem textualCase (a e : Bool) :
    ((words.drop 0).take 5 = ["טעמא", "דמת", "הא", "מחיים", "נותנין"] ∧
     (words.drop 5).take 9 = ["טעמא", "דאמר", "תנו", "הא", "לא", "אמר", "תנו", "אין", "נותנין"]) ∧
    (deliver169 a e false = true ↔ a = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases e <;> decide

theorem consequence (a e : Bool) :
    ((words.drop 14).take 7 = ["ושכיב", "מרע", "אע\"ג", "דלא", "אמר", "תנו", "נותנין"]) ∧
    (deliver169 a e true ≠ deliver169 a e false ↔ a = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases e <;> decide

end Talmud.WritingAndGivingBeforeDeath
