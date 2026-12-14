import VerifiedTalmud.Catalog
/-! 25b:12. The first flag marks fermentation, the second that Rabbi Yehuda’s view is followed; he makes taste the criterion, so it is liable even unfermented. Rabbi Yehuda of the mishna is taken as Rabbi Yehuda bar Il’ai; ר"נ is Rav Naḥman, who answers in Rabba bar Avuh’s name. The first flag marks water added, the second that more came out than was poured in; the Rabbis exempt it, even fermented, when no more came out than was poured. -/
namespace Talmud.FermentedGrapeWater
open Catalog

def words : List String := ["מני", "אי", "רבנן", "אע\"ג", "דהחמיץ", "אי", "ר'", "יהודה", "אע\"ג", "דלא", "החמיץ", "אמר", "ר\"נ", "אמר", "רבה", "בר", "אבוה"]

abbrev liableForTithe (fermented followsYehuda : Bool) := fermented || followsYehuda
abbrev rabbisExempt (addedWater moreThanPoured : Bool) := addedWater && !moreThanPoured

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 3 = ["אי", "ר'", "יהודה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 11).take 2 = ["אמר", "ר\"נ"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 13).take 4 = ["אמר", "רבה", "בר", "אבוה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 5).take 3 = ["אי", "ר'", "יהודה"]) ∧
    (liableForTithe f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 0).take 3 = ["מני", "אי", "רבנן"]) ∧
    (rabbisExempt true m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FermentedGrapeWater
