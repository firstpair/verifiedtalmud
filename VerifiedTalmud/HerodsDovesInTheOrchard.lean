import VerifiedTalmud.Catalog
/-! 139b:13. Reading 1 is hardesiot, named after Herod; reading 2 is hadrasiot, named after their place, so it names no person. Rabbi Ḥiyya and Rabbi Shimon teach the two readings; which teaches which is not said. Rabbi Shimon, Rabbi Ḥiyya’s colleague (Rabbi’s son), is left unnamed since plain ר' שמעון is not settled here. -/
namespace Talmud.HerodsDovesInTheOrchard
open Catalog

def words : List String := ["ואיזהו", "שאינו", "מזומן", "וכו':", "ר'", "חייא", "ור'", "שמעון", "חד", "תני", "הדרסיאות", "וחד", "תני", "הרדסיאות", "מאן", "דתני", "הרדסיאות", "על", "שם", "הורדוס", "ומאן", "דתני", "הדרסיאות", "על", "שם", "מקומן"]

abbrev namedFor (reading : Nat) : Option Person := if reading = 1 then some «herod» else none
abbrev readings : List String := ["hardesiot", "hadrasiot"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 4).take 2 = ["ר'", "חייא"]) else
  if p = «herod» then decide ((words.drop 19).take 1 = ["הורדוס"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «herod» = true ∧
     (words.drop 14).take 6 = ["מאן", "דתני", "הרדסיאות", "על", "שם", "הורדוס"]) ∧
    (namedFor 1 = some «herod» ∧ namedFor 2 = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «herod» = true ∧
     (words.drop 4).take 10 = ["ר'", "חייא", "ור'", "שמעון", "חד", "תני", "הדרסיאות", "וחד", "תני", "הרדסיאות"]) ∧
    (readings.length = 2 ∧ namedFor 2 ≠ namedFor 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HerodsDovesInTheOrchard
