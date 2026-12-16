import VerifiedTalmud.Catalog
/-! 8a:17. The question on 8a continues on 8b. Neither a monthly new moon by itself nor a Festival later in the month supplies both clues. The continuation supplies uniqueness of Rosh HaShana among Festivals with a covered moon. Given this premise and the next verse linking judgment to that Festival, the judgment date is fixed. -/
namespace Talmud.TheFestivalAtTheHiddenMoon
open Catalog

def words : List String := ["ממאי", "דתשרי", "הוא", "דכתיב", "(תהלים", "פא,", "ד)", "תקעו", "בחדש", "שופר", "בכסה", "ליום", "חגנו", "איזהו", "חג"]

abbrev candidate799 (festival covered : Bool) := festival && covered

theorem textualCase (f c : Bool) :
    ((words.drop 7).take 6 = ["תקעו", "בחדש", "שופר", "בכסה", "ליום", "חגנו"]) ∧
    (candidate799 f c = true ↔ f = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

theorem consequence (festival covered : Nat → Bool) (newYear judgment : Nat) :
    ((words.drop 13).take 2 = ["איזהו", "חג"]) ∧
    ((∀ d, candidate799 (festival d) (covered d) = true → d = newYear) → candidate799 (festival judgment) (covered judgment) = true → judgment = newYear) := by
  refine ⟨by decide, ?_⟩
  intro uniqueDate h
  exact uniqueDate judgment h

end Talmud.TheFestivalAtTheHiddenMoon
