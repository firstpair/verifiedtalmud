import VerifiedTalmud.Catalog
/-! 29a:18. The opening gives only the question formula. The two blessings are named on Rosh Hashanah 29b:1. Use the continuation concerning bread for matza and wine for sanctification. Assume an otherwise eligible reciter and hearer. The disputed case is a reciter who has already fulfilled the obligation. -/
namespace Talmud.RavasOpeningAboutTheTwoBlessings
open Catalog

def words : List String := ["בעי", "רבא"]

abbrev questioner := «rava»
abbrev discharges (mitzvaCounts fulfilled : Bool) := !fulfilled || mitzvaCounts

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["בעי", "רבא"]) ∧
    (questioner = «rava» ∧ words = ["בעי","רבא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["בעי", "רבא"]) ∧
    (discharges true f ≠ discharges false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RavasOpeningAboutTheTwoBlessings
