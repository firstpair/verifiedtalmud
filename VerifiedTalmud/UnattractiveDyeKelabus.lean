import VerifiedTalmud.Catalog
/-! 100b:4. Step 0 is the gloss of “unattractively”, step 1 the gloss of kelabus. Rav Naḥman cites Rabba bar bar Ḥana for the first. Rabba bar Shmuel explains the word kelabus. -/
namespace Talmud.UnattractiveDyeKelabus
open Catalog

def words : List String := ["גמ׳", "מאי", "כאור", "אמר", "ר\"נ", "אמר", "רבה", "בר", "בר", "חנה", "כלבוס", "מאי", "כלבוס", "אמר", "רבה", "בר", "שמואל"]

abbrev explains (step : Nat) (p : Person) : Bool := if step = 0 then decide (p = «rabbah-bar-bar-chanah») else decide (p = «rabbah-bar-shmuel»)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 5).take 5 = ["אמר", "רבה", "בר", "בר", "חנה"]) else
  if p = «rabbah-bar-shmuel» then decide ((words.drop 13).take 4 = ["אמר", "רבה", "בר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 5).take 6 = ["אמר", "רבה", "בר", "בר", "חנה", "כלבוס"]) ∧
    (explains 0 «rabbah-bar-bar-chanah» = true ∧ explains 0 «rabbah-bar-shmuel» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 11).take 6 = ["מאי", "כלבוס", "אמר", "רבה", "בר", "שמואל"]) ∧
    (explains 1 «rabbah-bar-shmuel» = true ∧ explains 1 «rabbah-bar-bar-chanah» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnattractiveDyeKelabus
