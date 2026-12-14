import VerifiedTalmud.Catalog
/-! 14a:1. Count the owner of the mound and the owner of the ditch. The flag records owning the mound. Each wants what the other has. -/
namespace Talmud.MoundAndDitchParable
open Catalog

def words : List String := ["משל", "דאחשורוש", "והמן", "למה", "הדבר", "דומה", "לשני", "בני", "אדם", "לאחד", "היה", "לו", "תל", "בתוך", "שדהו", "ולאחד", "היה", "לו", "חריץ", "בתוך", "שדהו", "בעל", "חריץ", "אמר", "מי", "יתן", "לי", "תל", "זה", "בדמים", "בעל", "התל", "אמר", "מי", "יתן", "לי", "חריץ", "זה", "בדמים"]

abbrev wantsMound (hasMound : Bool) := !hasMound

def inPassage (p : Person) : Bool :=
  if p = «ahasuerus» then decide ((words.drop 1).take 1 = ["דאחשורוש"]) else
  if p = «haman» then decide ((words.drop 2).take 1 = ["והמן"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «ahasuerus» = true ∧
     inPassage «haman» = true ∧
     (words.drop 9).take 12 = ["לאחד", "היה", "לו", "תל", "בתוך", "שדהו", "ולאחד", "היה", "לו", "חריץ", "בתוך", "שדהו"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «ahasuerus» = true ∧
     inPassage «haman» = true ∧
     (words.drop 21).take 9 = ["בעל", "חריץ", "אמר", "מי", "יתן", "לי", "תל", "זה", "בדמים"]) ∧
    (wantsMound a ≠ wantsMound b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MoundAndDitchParable
