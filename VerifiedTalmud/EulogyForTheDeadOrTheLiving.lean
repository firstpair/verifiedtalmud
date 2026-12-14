import VerifiedTalmud.Catalog
/-! 46b:21–22. The first flag marks that a eulogy is for the living, the second that the deceased is pleased by it; Sarah was pleased that Abraham was honoured through her. The righteous are pleased when people are honoured through them, so the proof fails either way. -/
namespace Talmud.EulogyForTheDeadOrTheLiving
open Catalog

def paragraph21 : List String := ["ת\"ש", "(בראשית", "כג,", "ב)", "ויבא", "אברהם", "לספוד", "לשרה", "ולבכותה", "ואי", "אמרת", "משום", "יקרא", "דחיי", "הוא", "משום", "יקרא", "דאברהם", "משהו", "לה", "לשרה", "שרה", "גופה", "ניחא", "לה", "כי", "היכי", "דמייקר", "בה", "אברהם"]
def paragraph22 : List String := ["ת\"ש", "וספדו", "לו", "כל", "ישראל", "וקברו", "אותו", "ואי", "אמרת", "משום", "יקרא", "דחיי", "הוא", "הנך", "בני", "יקרא", "נינהו", "ניחא", "להו", "לצדיקיא", "דמייקרי", "בהו", "אינשי"]

def words : List String := paragraph21 ++ paragraph22
abbrev eulogyStillDue (forLiving deceasedPleased : Bool) := !forLiving || deceasedPleased

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 4).take 2 = ["ויבא", "אברהם"]) else
  if p = «sarah» then decide ((words.drop 7).take 1 = ["לשרה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «sarah» = true ∧
     (words.drop 21).take 9 = ["שרה", "גופה", "ניחא", "לה", "כי", "היכי", "דמייקר", "בה", "אברהם"]) ∧
    (eulogyStillDue true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «abraham» = true ∧
     inPassage «sarah» = true ∧
     (words.drop 47).take 6 = ["ניחא", "להו", "לצדיקיא", "דמייקרי", "בהו", "אינשי"]) ∧
    (eulogyStillDue true true = true ∧ eulogyStillDue false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EulogyForTheDeadOrTheLiving
