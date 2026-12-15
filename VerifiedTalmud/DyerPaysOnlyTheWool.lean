import VerifiedTalmud.Catalog
/-! 99a:1. The numbers are the value of the wool and of the dye’s improvement. The dyer pays the value of the wool only; if the craftsman did not own the improvement he would pay for it too. Since he pays less than wool and improvement whenever the improvement has value, the craftsman acquires the improvement of the article. -/
namespace Talmud.DyerPaysOnlyTheWool
open Catalog

def words : List String := ["והקדיחו", "יורה", "נותן", "לו", "דמי", "צמרו", "דמי", "צמרו", "אין", "דמי", "צמרו", "ושבחו", "לא", "לאו", "שהקדיחו", "לאחר", "נפילה", "דאיכא", "שבחא", "ושמע", "מינה", "אומן", "קונה", "בשבח", "כלי"]

abbrev owed (wool improvement : Nat) (craftsmanAcquires : Bool) : Nat := if craftsmanAcquires then wool else wool + improvement

theorem textualCase (w i : Nat) :
    ((words.drop 0).take 6 = ["והקדיחו", "יורה", "נותן", "לו", "דמי", "צמרו"]) ∧
    (owed w i true = w ∧ owed w i false = w + i) := by
  refine ⟨by decide, ?_⟩
  simp [owed] <;> omega

theorem consequence (w i : Nat) :
    ((words.drop 19).take 6 = ["ושמע", "מינה", "אומן", "קונה", "בשבח", "כלי"]) ∧
    (0 < i → owed w i true < owed w i false) := by
  refine ⟨by decide, ?_⟩
  simp [owed] <;> omega

end Talmud.DyerPaysOnlyTheWool
