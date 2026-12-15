import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 79b:12. Yehoshua ben Beteira reports actual levirate marriage in the Jerusalem case. The narrower reading admits only halitza. The aligned explanation takes the testimony as establishing that marriage too is permitted in this class. -/
namespace Talmud.TheWitnessAndTheCaseOfBenMegusat
open Catalog

def words : List String := ["דיקא", "נמי", "דקתני", "העיד", "ר'", "יהושע", "בן", "בתירא", "על", "בן", "מגוסת", "שהיה", "בירושלים", "סריס", "אדם", "ויבמו", "את", "אשתו", "לקיים", "דברי", "ר\"ע", "ש\"מ"]

inductive Rite where | release | marriage deriving DecidableEq
abbrev admits (releaseOnly : Bool) (rite : Rite) := !releaseOnly || decide (rite = .release)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-ben-beteira» then decide ((words.drop 5).take 3 = ["יהושע", "בן", "בתירא"]) else
  if p = «ben-megusat» then decide ((words.drop 9).take 2 = ["בן", "מגוסת"]) else
  if p = «rabbi-akiva» then decide ((words.drop 20).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-ben-beteira» = true ∧
     inPassage «ben-megusat» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 8 = ["העיד", "ר'", "יהושע", "בן", "בתירא", "על", "בן", "מגוסת"] ∧
     (words.drop 15).take 3 = ["ויבמו", "את", "אשתו"]) ∧
    (admits true .release = true ∧ admits true .marriage = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehoshua-ben-beteira» = true ∧
     inPassage «ben-megusat» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 7 = ["ויבמו", "את", "אשתו", "לקיים", "דברי", "ר\"ע", "ש\"מ"]) ∧
    (admits r .marriage = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheWitnessAndTheCaseOfBenMegusat
