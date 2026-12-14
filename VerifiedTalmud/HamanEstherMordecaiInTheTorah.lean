import VerifiedTalmud.Catalog
/-! 139b:11–12. The question is answered with “Have you eaten of [hamin] the tree” in Genesis, spelled like Haman; the definition records the book of each allusion. Esther is heard in “I will hide [haster astir]” in Deuteronomy, and Mordecai in “pure myrrh [mar deror]”, rendered mira dakhya, in Exodus. -/
namespace Talmud.HamanEstherMordecaiInTheTorah
open Catalog

def paragraph11 : List String := ["המן", "מן", "התורה", "מנין", "(בראשית", "ג,", "יא)", "המן", "העץ"]
def paragraph12 : List String := ["אסתר", "מן", "התורה", "מנין", "(דברים", "לא,", "יח)", "ואנכי", "הסתר", "אסתיר", "מרדכי", "מן", "התורה", "מנין", "דכתיב", "(שמות", "ל,", "כג)", "מר", "דרור", "ומתרגמינן", "מירא", "דכיא:"]

def words : List String := paragraph11 ++ paragraph12
def hintBook (p : Person) : String := if p = «haman» then "Genesis" else if p = «esther» then "Deuteronomy" else if p = «mordekhai» then "Exodus" else ""

def inPassage (p : Person) : Bool :=
  if p = «haman» then decide ((words.drop 0).take 3 = ["המן", "מן", "התורה"]) else
  if p = «esther» then decide ((words.drop 9).take 3 = ["אסתר", "מן", "התורה"]) else
  if p = «mordekhai» then decide ((words.drop 19).take 3 = ["מרדכי", "מן", "התורה"]) else
  false

theorem textualCase  :
    (inPassage «haman» = true ∧
     inPassage «esther» = true ∧
     inPassage «mordekhai» = true ∧
     (words.drop 7).take 2 = ["המן", "העץ"]) ∧
    (hintBook «haman» = "Genesis") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «haman» = true ∧
     inPassage «esther» = true ∧
     inPassage «mordekhai» = true ∧
     (words.drop 16).take 3 = ["ואנכי", "הסתר", "אסתיר"]) ∧
    (hintBook «esther» = "Deuteronomy" ∧ hintBook «mordekhai» = "Exodus") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HamanEstherMordecaiInTheTorah
