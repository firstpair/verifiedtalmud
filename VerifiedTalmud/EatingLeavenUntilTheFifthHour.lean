import VerifiedTalmud.Catalog
/-! 4b:8. The flag marks that we follow Rabbi Meir: one eats through the fifth hour and burns at the beginning of the sixth. Under either view eating ends before the burning hour. ר"מ is Rabbi Meir. With the same flag, Rabbi Yehuda lets one eat through the fourth hour and suspend the leaven through the fifth, so there is one suspended hour only in his view. -/
namespace Talmud.EatingLeavenUntilTheFifthHour
open Catalog

def words : List String := ["תנן", "התם", "ר\"מ", "אומר", "אוכלין", "כל", "חמש", "ושורפין", "בתחלת", "שש", "ר'", "יהודה", "אומר", "אוכלין", "כל", "ארבע", "ותולין", "כל", "חמש", "ושורפין", "בתחלת", "שש", "דכולי", "עלמא", "מיהא", "חמץ", "משש", "שעות", "ולמעלה", "אסור", "מנלן"]

abbrev lastEatingHour (meirView : Bool) : Nat := if meirView then 5 else 4
abbrev burnHour : Nat := 6
abbrev suspendedHours (meirView : Bool) : Nat := burnHour - 1 - lastEatingHour meirView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 8 = ["ר\"מ", "אומר", "אוכלין", "כל", "חמש", "ושורפין", "בתחלת", "שש"]) ∧
    (lastEatingHour m < burnHour ∧ (lastEatingHour m = 5 ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 6 = ["אוכלין", "כל", "ארבע", "ותולין", "כל", "חמש"]) ∧
    (suspendedHours m = 1 ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.EatingLeavenUntilTheFifthHour
