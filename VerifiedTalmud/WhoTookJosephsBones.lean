import VerifiedTalmud.Catalog
/-! 13b:5. Exodus says Moses took Joseph’s bones; Joshua says the children of Israel brought them up. The flag marks the Exodus verse. Both verses speak of the bones of Joseph; the Gemara notes the contradiction. The flag marks that they were taken. -/
namespace Talmud.WhoTookJosephsBones
open Catalog

def words : List String := ["קשו", "קראי", "אהדדי", "כתיב", "(שמות", "יג,", "יט)", "ויקח", "משה", "את", "עצמות", "יוסף", "עמו", "וכתיב", "ואת", "עצמות", "יוסף", "אשר", "העלו", "בני", "ישראל", "וגו'"]

abbrev bonesTakenBy (verseInExodus : Bool) : String := if verseInExodus then "Moses" else "the children of Israel"
abbrev bonesOf (p : Person) (taken : Bool) : Bool := decide (p = «joseph») && taken

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 8).take 1 = ["משה"]) else
  if p = «joseph» then decide ((words.drop 11).take 1 = ["יוסף"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 7).take 6 = ["ויקח", "משה", "את", "עצמות", "יוסף", "עמו"]) ∧
    (bonesTakenBy true = "Moses" ∧ bonesTakenBy false = "the children of Israel") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «moses» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 14).take 7 = ["ואת", "עצמות", "יוסף", "אשר", "העלו", "בני", "ישראל"]) ∧
    (bonesOf «joseph» t = t ∧ bonesOf «moses» t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WhoTookJosephsBones
