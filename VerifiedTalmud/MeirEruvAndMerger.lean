import VerifiedTalmud.Catalog
/-! 73b:10. The flags record a courtyard eruv, an alley merger and that most residents made the eruv. The concern is that children forget the institution of the eruv. A majority that made one removes it. -/
namespace Talmud.MeirEruvAndMerger
open Catalog

def words : List String := ["כולה", "רבי", "מאיר", "היא", "וטעמא", "מאי", "אמר", "רבי", "מאיר", "בעינן", "עירוב", "ובעינן", "שיתוף", "שלא", "לשכח", "תורת", "עירוב", "מן", "התינוקות", "והכא", "כיון", "דרובה", "עירבו", "לא", "משתכחא"]

abbrev permitted (eruv merger majority : Bool) := merger && (eruv || majority)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["מאיר"]) else
  false

theorem textualCase (e s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 4 = ["בעינן", "עירוב", "ובעינן", "שיתוף"]) ∧
    (permitted e s false = true ↔ e = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 5 = ["כיון", "דרובה", "עירבו", "לא", "משתכחא"]) ∧
    (permitted false true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MeirEruvAndMerger
