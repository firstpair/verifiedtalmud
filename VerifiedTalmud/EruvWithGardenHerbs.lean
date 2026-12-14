import VerifiedTalmud.Catalog
/-! 28a:6. Record the two links of the chain. Three are fit for an eruv and two are not. -/
namespace Talmud.EruvWithGardenHerbs
open Catalog

def words : List String := ["א\"ר", "יהודה", "משמיה", "דרב", "שמואל", "בר", "שילת", "משמיה", "דרב", "מערבין", "בפעפועין", "ובחלגלוגות", "ובגודגדניות", "אבל", "לא", "בחזיז", "ולא", "בכפניות"]

abbrev source (p : Person) : Option Person := if p = «rav-yehudah-b-yechezkel» then some «rabbi-shmuel-b-shilat» else if p = «rabbi-shmuel-b-shilat» then some «rav» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["יהודה", "משמיה"]) else
  if p = «rabbi-shmuel-b-shilat» then decide ((words.drop 3).take 4 = ["דרב", "שמואל", "בר", "שילת"]) else
  if p = «rav» then decide ((words.drop 7).take 3 = ["משמיה", "דרב", "מערבין"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-shmuel-b-shilat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 7 = ["משמיה", "דרב", "שמואל", "בר", "שילת", "משמיה", "דרב"]) ∧
    (source «rav-yehudah-b-yechezkel» = some «rabbi-shmuel-b-shilat» ∧ source «rabbi-shmuel-b-shilat» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (fit unfit : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-shmuel-b-shilat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 8 = ["בפעפועין", "ובחלגלוגות", "ובגודגדניות", "אבל", "לא", "בחזיז", "ולא", "בכפניות"]) ∧
    (fit = 3 → unfit = 2 → fit + unfit = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EruvWithGardenHerbs
