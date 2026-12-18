import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 102a:9. Rabba bar Shmuel, Rabba bar Sheila or Rabba bar Shimi, each citing Rav Ḥisda or Rav Yosef (102a:10). The mnemonic lists the three patronymics. -/
namespace Talmud.ShmuelSheilaShimi
open Catalog

def words : List String := ["(סימן", "שמואל", "שילא", "שימי)"]

def context102ap10 : List String := ["אמר", "רבה", "בר", "שמואל", "אמר", "רב", "חסדא", "ואיתימא", "רב", "יוסף", "ואמרי", "לה", "אמר", "רבה", "בר", "שילא", "אמר", "רב", "חסדא", "ואיתימא", "רב", "יוסף", "ואמרי", "לה", "רבה", "בר", "שימי", "אמר", "רב", "חסדא", "ואיתימא", "רב", "יוסף", "מאי", "טעמא", "דר\"מ"]
abbrev fathers2379 : List String := ["Shmuel","Sheila","Shimi"]
def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-shmuel» then decide ((context102ap10.drop 1).take 3 = ["רבה", "בר", "שמואל"]) else
  if p = «rabba-bar-sheila» then decide ((context102ap10.drop 13).take 3 = ["רבה", "בר", "שילא"]) else
  if p = «rabbah-b-shimi» then decide ((context102ap10.drop 24).take 3 = ["רבה", "בר", "שימי"]) else
  if p = «rav-chisda» then decide ((context102ap10.drop 4).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context102ap10.drop 8).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     inPassage «rabbah-b-shimi» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 2 = ["(סימן", "שמואל"]) ∧
    (fathers2379.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     inPassage «rabbah-b-shimi» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 2).take 2 = ["שילא", "שימי)"]) ∧
    (fathers2379.contains "Sheila" = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelSheilaShimi
