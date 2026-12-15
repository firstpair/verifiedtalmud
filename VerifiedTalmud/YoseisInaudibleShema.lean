import VerifiedTalmud.Catalog
/-! 15a:26. The flags mark that Rabbi Yosei’s view is followed and that the reading was not audible. The Gemara asks how we know it is Rabbi Yosei, the Tanna Rabbi Yose ben Ḥalafta. Same flags. On his view an inaudible reading is invalid even after the fact. -/
namespace Talmud.YoseisInaudibleShema
open Catalog

def words : List String := ["ממאי", "דרבי", "יוסי", "היא", "ודיעבד", "נמי", "לא"]

abbrev invalidAfter (yoseView inaudible : Bool) : Bool := yoseView && inaudible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 1 = ["יוסי"]) else
  false

theorem textualCase (y i : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 4 = ["ממאי", "דרבי", "יוסי", "היא"]) ∧
    (invalidAfter y i = true → y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 3 = ["ודיעבד", "נמי", "לא"]) ∧
    (invalidAfter true i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.YoseisInaudibleShema
