import VerifiedTalmud.Catalog
/-! 91a:8–9. Rabbi Yehuda forbids it, Rabbi Yosei permits it; neither permits it for a hundred who cannot eat an olive’s bulk. No; the first flag marks women and slaves in the group, the second minors. -/
namespace Talmud.PaschalLambForAnIndividual
open Catalog

def paragraph8 : List String := ["מתני׳", "אין", "שוחטין", "את", "הפסח", "על", "היחיד", "דברי", "רבי", "יהודה", "ורבי", "יוסי", "מתיר", "ואפילו", "חבורה", "של", "מאה", "שאינן", "יכולין", "לאכול", "כזית", "אין", "שוחטין", "עליהן"]
def paragraph9 : List String := ["ואין", "עושין", "חבורת", "נשים", "ועבדים", "וקטנים:"]

def words : List String := paragraph8 ++ paragraph9
abbrev maySlaughterFor (people : Nat) (canEatOlive yoseiView : Bool) : Bool := canEatOlive && (yoseiView || decide (people ≥ 2))
abbrev mayFormGroup (womenAndSlaves minors : Bool) := !(womenAndSlaves && minors)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 1 = ["יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 11).take 1 = ["יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 6 = ["אין", "שוחטין", "את", "הפסח", "על", "היחיד"]) ∧
    (maySlaughterFor 1 true false = false ∧ maySlaughterFor 1 true true = true ∧ maySlaughterFor 100 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 24).take 6 = ["ואין", "עושין", "חבורת", "נשים", "ועבדים", "וקטנים:"]) ∧
    (mayFormGroup true true = false ∧ mayFormGroup true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PaschalLambForAnIndividual
