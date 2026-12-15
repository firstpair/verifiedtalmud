import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 81b:19. Follow the aligned reading that Creator and Provider designate one divine referent. Retain the alternative attribution to the Rabbis or Rabba bar Mari. Compare referents alone. -/
namespace Talmud.TwoReadingsOfTheCurse
open Catalog

def words : List String := ["והמקלל", "בקוסם:", "תני", "רב", "יוסף", "יכה", "קוסם", "את", "קוסמו", "רבנן", "ואיתימא", "רבה", "בר", "מרי", "אמרי", "יכהו", "קוסם", "לו", "ולקונו", "ולמקנו:"]

inductive Target where | divine | opponent deriving DecidableEq
abbrev included (expanded : Bool) (t : Target) := t = .divine ∨ expanded = true

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 3 = ["תני", "רב", "יוסף"]) else
  if p = «rabbah-b-mari» then decide ((words.drop 10).take 4 = ["ואיתימא", "רבה", "בר", "מרי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     (words.drop 5).take 4 = ["יכה", "קוסם", "את", "קוסמו"] ∧
     (words.drop 15).take 5 = ["יכהו", "קוסם", "לו", "ולקונו", "ולמקנו:"]) ∧
    (included e .divine) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (t : Target) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     (words.drop 9).take 6 = ["רבנן", "ואיתימא", "רבה", "בר", "מרי", "אמרי"] ∧
     (words.drop 17).take 3 = ["לו", "ולקונו", "ולמקנו:"]) ∧
    ((included true t ∧ ¬ included false t) ↔ t = .opponent) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoReadingsOfTheCurse
