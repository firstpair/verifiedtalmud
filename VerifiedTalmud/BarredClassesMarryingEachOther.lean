import VerifiedTalmud.Catalog
/-! 74a:10. The first flag says both are barred from the congregation, the second selects Rabbi Yehuda’s view. The first Tanna permits them to marry each other. The first flag selects Rabbi Yehuda’s view, the second says the two share the same flaw. Rabbi Yehuda forbids marriage between those with different flaws. -/
namespace Talmud.BarredClassesMarryingEachOther
open Catalog

def words : List String := ["מתני׳", "כל", "האסורין", "לבא", "בקהל", "מותרים", "לבא", "זה", "בזה", "רבי", "יהודה", "אוסר"]

abbrev mayIntermarry (bothBarred yehudahView : Bool) := bothBarred && !yehudahView
abbrev yehudahForbids (yehudahView sameFlaw : Bool) := yehudahView && !sameFlaw

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 3 = ["רבי", "יהודה", "אוסר"]) else
  false

theorem textualCase (b y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 8 = ["כל", "האסורין", "לבא", "בקהל", "מותרים", "לבא", "זה", "בזה"]) ∧
    (mayIntermarry b y = true ↔ b = true ∧ y = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases y <;> decide

theorem consequence (y s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 3 = ["רבי", "יהודה", "אוסר"]) ∧
    (yehudahForbids y s = true ↔ y = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases s <;> decide

end Talmud.BarredClassesMarryingEachOther
