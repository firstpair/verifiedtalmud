import VerifiedTalmud.Catalog
/-! 51b:11. Compare the two blessings alone. The school of Shammai assigns precedence to the sanctity of the day. Wine precedes the day in its order. Each blessing moves to the complementary position, and neither disappears. -/
namespace Talmud.DayAndWineOrder
open Catalog

def words : List String := ["מתני׳", "אלו", "דברים", "שבין", "בית", "שמאי", "ובין", "בית", "הלל", "בסעודה", "בית", "שמאי", "אומרים", "מברך", "על", "היום", "ואחר", "כך", "מברך", "על", "היין", "ובית", "הלל", "אומרים", "מברך", "על", "היין", "ואחר", "כך", "מברך", "על", "היום"]

inductive Blessing where
  | day | wine
  deriving DecidableEq
def position (shammai : Bool) : Blessing → Nat
  | .day => if shammai then 1 else 2
  | .wine => if shammai then 2 else 1

theorem textualCase (school : Bool) :
    ((words.drop 10).take 11 = ["בית", "שמאי", "אומרים", "מברך", "על", "היום", "ואחר", "כך", "מברך", "על", "היין"]) ∧
    (position school .day < position school .wine ↔ school = true) := by
  refine ⟨by decide, ?_⟩
  cases school <;> decide

theorem consequence (x : Blessing) :
    ((words.drop 21).take 11 = ["ובית", "הלל", "אומרים", "מברך", "על", "היין", "ואחר", "כך", "מברך", "על", "היום"]) ∧
    (position false .wine = 1 ∧ position false x + position true x = 3) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.DayAndWineOrder
