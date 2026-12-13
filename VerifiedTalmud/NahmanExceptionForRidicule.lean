import VerifiedTalmud.Catalog
/-! 63b:11. For an act of mockery, escaping this specific prohibition requires the target to fall within the stated exception. The example concerning Bel and Nebo illustrates a target-specific exception. In this model only mockery directed there changes result compared with a blanket ban. -/
namespace Talmud.NahmanExceptionForRidicule
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "כל", "ליצנותא", "אסירא", "חוץ", "מליצנותא", "דעבודת", "כוכבים", "דשריא", "דכתיב", "כרע", "בל", "קרס", "נבו", "קרסו", "כרעו", "יחדו", "לא", "יכלו", "מלט", "משא"]

def excluded (mockery idolTarget : Bool) := mockery && !idolTarget

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 8 = ["כל", "ליצנותא", "אסירא", "חוץ", "מליצנותא", "דעבודת", "כוכבים", "דשריא"]) ∧
    (excluded true t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (m t : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 6).take 4 = ["חוץ", "מליצנותא", "דעבודת", "כוכבים"] ∧
     (words.drop 12).take 4 = ["כרע", "בל", "קרס", "נבו"]) ∧
    (excluded m t ≠ m ↔ m = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases t <;> decide

end Talmud.NahmanExceptionForRidicule
