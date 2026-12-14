import VerifiedTalmud.Catalog
/-! 42b:6. “Of Gath” is read as threshing, and the written “caves” beside the read “ranks” as uncovering: two readings. The place name Gath and the written form “me’arot”. -/
namespace Talmud.GoliathOfGathReadings
open Catalog

def words : List String := ["וגלית", "שמו", "מגת", "תני", "רב", "יוסף", "שהכל", "דשין", "את", "אמו", "כגת", "כתיב", "מערות", "וקרינן", "מערכות", "תני", "רב", "יוסף", "שהכל", "הערו", "באמו"]

abbrev readings : List (String × String) := [("מגת", "דשין"), ("מערות", "הערו")]

def inPassage (p : Person) : Bool :=
  if p = «goliath» then decide ((words.drop 0).take 1 = ["וגלית"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 3 = ["תני", "רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «goliath» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 6).take 5 = ["שהכל", "דשין", "את", "אמו", "כגת"]) ∧
    (readings.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «goliath» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 11).take 4 = ["כתיב", "מערות", "וקרינן", "מערכות"]) ∧
    (readings.map Prod.fst = ["מגת", "מערות"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GoliathOfGathReadings
