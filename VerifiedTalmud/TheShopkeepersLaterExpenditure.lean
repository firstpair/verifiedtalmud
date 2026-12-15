import VerifiedTalmud.Catalog
/-! 54b:9. Use ordered event times for recollection, delivery by a competent agent and a later unwitting expenditure. Track only the shopkeeper. Assume no earlier use of the consecrated money. Show the threshold is exact at expenditure. -/
namespace Talmud.TheShopkeepersLaterExpenditure
open Catalog

def words : List String := ["כר'", "יהודה", "בהקדש", "מאי", "היא", "דתנן", "שילח", "ביד", "פיקח", "ונזכר", "עד", "שלא", "הגיע", "אצל", "חנווני", "חנווני", "מעל", "לכשיוציא"]

abbrev scenario (remembered arrival spend : Nat) := remembered < arrival ∧ arrival < spend
abbrev incurred (spend now : Nat) := spend ≤ now

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["כר'", "יהודה"]) else
  false

theorem textualCase (r a s : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 9 = ["שילח", "ביד", "פיקח", "ונזכר", "עד", "שלא", "הגיע", "אצל", "חנווני"]) ∧
    (scenario r a s → ¬ incurred s a) := by
  refine ⟨by decide, ?_⟩
  unfold scenario incurred; omega

theorem consequence (s n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 3 = ["חנווני", "מעל", "לכשיוציא"]) ∧
    (incurred s s ∧ (n < s → ¬ incurred s n)) := by
  refine ⟨by decide, ?_⟩
  unfold incurred; omega

end Talmud.TheShopkeepersLaterExpenditure
