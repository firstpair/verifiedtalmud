import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 151a:4. The nearby accounts identify Zutra bar Tuviah and Amram the Pious. The list preserves the order of named cues and omits descriptive words. The following stories give the patronymics for Tovi and Dimi. The mnemonic ends with Rav Yosef, distinct from the Yosef in Dimi’s patronymic. -/
namespace Talmud.ZutraAndAmramInTheGiftMnemonic
open Catalog

def words : List String := ["(סימן", "זוטרא", "אימיה", "דעמרם", "מתרתי", "אחוותא", "רב", "טובי", "ורב", "דימי", "ורב", "יוסף)"]

abbrev personsInOrder : List Person := [«rav-zutra-b-tuviah»,«rav-amram-the-pious»,«rav-tovi-b-matana»,«rav-dimi-b-yosef»,«rav-yosef-b-chiyya»]

def inPassage (p : Person) : Bool :=
  if p = «rav-zutra-b-tuviah» then decide ((words.drop 1).take 1 = ["זוטרא"]) else
  if p = «rav-amram-the-pious» then decide ((words.drop 3).take 1 = ["דעמרם"]) else
  if p = «rav-tovi-b-matana» then decide ((words.drop 6).take 2 = ["רב", "טובי"]) else
  if p = «rav-dimi-b-yosef» then decide ((words.drop 8).take 2 = ["ורב", "דימי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 10).take 2 = ["ורב", "יוסף)"]) else
  false

theorem textualCase  :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav-amram-the-pious» = true ∧
     inPassage «rav-tovi-b-matana» = true ∧
     inPassage «rav-dimi-b-yosef» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 1).take 3 = ["זוטרא", "אימיה", "דעמרם"]) ∧
    (personsInOrder.take 2 = [«rav-zutra-b-tuviah»,«rav-amram-the-pious»]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav-amram-the-pious» = true ∧
     inPassage «rav-tovi-b-matana» = true ∧
     inPassage «rav-dimi-b-yosef» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 4).take 8 = ["מתרתי", "אחוותא", "רב", "טובי", "ורב", "דימי", "ורב", "יוסף)"]) ∧
    (personsInOrder.drop 2 = [«rav-tovi-b-matana»,«rav-dimi-b-yosef»,«rav-yosef-b-chiyya»] ∧ personsInOrder.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZutraAndAmramInTheGiftMnemonic
