import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 106b:10. Mar bar Idi objects to separate writing. Model the aligned explanation of Mar Zutra’s practice by allowing the passage for the halitza document. The ruling follows Mar Zutra. Within this model changing the purpose matters precisely for an excerpt. -/
namespace Talmud.TheWrittenPassageAndTheObjection
open Catalog

def words : List String := ["מר", "זוטרא", "משרטט", "וכתיב", "לכולא", "פרשה", "מתקיף", "לה", "מר", "בר", "אידי", "והא", "לא", "ניתן", "ליכתב", "והלכתא", "כוותיה", "דמר", "זוטרא"]

abbrev writing2098 (separate document : Bool) := !separate || document

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 0).take 2 = ["מר", "זוטרא"]) else
  if p = «mar-bar-idi-yevamot» then decide ((words.drop 8).take 3 = ["מר", "בר", "אידי"]) else
  false

theorem textualCase (s d : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «mar-bar-idi-yevamot» = true ∧
     (words.drop 0).take 15 = ["מר", "זוטרא", "משרטט", "וכתיב", "לכולא", "פרשה", "מתקיף", "לה", "מר", "בר", "אידי", "והא", "לא", "ניתן", "ליכתב"]) ∧
    (writing2098 s d ≠ (!s) ↔ s = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «mar-bar-idi-yevamot» = true ∧
     (words.drop 15).take 4 = ["והלכתא", "כוותיה", "דמר", "זוטרא"]) ∧
    (writing2098 s true ≠ writing2098 s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheWrittenPassageAndTheObjection
