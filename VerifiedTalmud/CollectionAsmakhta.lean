import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 66b:10–11. A true flag marks a conditional commitment of the kind called asmakhta. Compare the formula for collection with the designated-payment formula proposed next. Only the asmakhta flag is modeled. -/
namespace Talmud.CollectionAsmakhta
open Catalog

def paragraph10 : List String := ["א\"ל", "רב", "הונא", "בריה", "דרב", "נתן", "לרב", "פפא", "מי", "קאמר", "ליה", "קני", "לגוביינא", "אמר", "ליה", "מר", "זוטרא", "בריה", "דרב", "מרי", "לרבינא", "ואי", "אמר", "קני", "למיגבא", "מיניה", "קני", "סוף", "סוף", "אסמכתא", "היא", "ואסמכתא", "לא", "קניא"]
def paragraph11 : List String := ["אלא", "אפותיקי", "דקאמר", "רב", "פפא", "מאי", "היא", "דאמר", "ליה", "לא", "יהא", "לך", "פרעון", "אלא", "מזו"]

def words : List String := paragraph10 ++ paragraph11
abbrev acquires (asmakhta : Bool) := !asmakhta

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-rav-natan» then decide ((words.drop 2).take 4 = ["הונא", "בריה", "דרב", "נתן"]) else
  if p = «rav-pappa» then decide ((words.drop 7).take 1 = ["פפא"]) else
  if p = «mar-zutra-b-rav-mari» then decide ((words.drop 15).take 5 = ["מר", "זוטרא", "בריה", "דרב", "מרי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «mar-zutra-b-rav-mari» = true ∧
     (words.drop 27).take 7 = ["סוף", "סוף", "אסמכתא", "היא", "ואסמכתא", "לא", "קניא"]) ∧
    (acquires a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «mar-zutra-b-rav-mari» = true ∧
     (words.drop 43).take 6 = ["לא", "יהא", "לך", "פרעון", "אלא", "מזו"]) ∧
    (acquires a ≠ acquires b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CollectionAsmakhta
