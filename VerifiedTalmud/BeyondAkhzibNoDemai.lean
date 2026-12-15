import VerifiedTalmud.Catalog
/-! 1:1:4. The first flag marks produce from Akhzib and beyond, the second doubtful (demai) produce. Beyond Akhzib it is free from demai, and the Mishnah is said to support Rebbi Joḥanan. The flags are as before. Beyond Akhzib there is no difference between demai and certainly untithed produce; the status depends only on the place. -/
namespace Talmud.BeyondAkhzibNoDemai
open Catalog

def words : List String := ["מַתְנִיתָא", "מְסַיְיעָא", "לְרִבִּי", "יוֹחָנָן", "מִגְּזִיב", "וּלְהַלָּן", "פָּטוּר", "מִן", "הַדְּמַאי.", "שַׁנְיָיא", "הִיא", "מִגְּזִיב", "לְהַלָּן", "בֵּין", "דְּמַאי", "בֵּין", "וַדַּאי.", "אוּף", "הָכָא", "לָא", "שַׁנְיָיא", "בֵּין", "דְּמַאי", "בֵּין", "וַדַּאי."]

abbrev exempt (beyondAkhzib demai : Bool) : Bool := beyondAkhzib

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["לְרִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 4 = ["מִגְּזִיב", "וּלְהַלָּן", "פָּטוּר", "מִן"]) ∧
    (exempt true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 7 = ["שַׁנְיָיא", "הִיא", "מִגְּזִיב", "לְהַלָּן", "בֵּין", "דְּמַאי", "בֵּין"]) ∧
    (exempt b true = exempt b false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BeyondAkhzibNoDemai
