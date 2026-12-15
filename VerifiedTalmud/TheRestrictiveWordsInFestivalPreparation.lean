import VerifiedTalmud.Catalog
/-! 83b:14. Extract the words following the parenthesized verse reference. The first word excludes preparatory means. The second is repeated at the end without its subsequent explanation. -/
namespace Talmud.TheRestrictiveWordsInFestivalPreparation
open Catalog

def words : List String := ["רבא", "אמר", "אמר", "קרא", "(שמות", "יב,", "טז)", "הוא", "לבדו", "יעשה", "לכם", "הוא", "ולא", "מכשיריו", "לבדו"]

abbrev verseOpening := (words.drop 7).take 2
abbrev exposition := words.drop 11

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["רבא", "אמר", "אמר", "קרא"] ∧
     (words.drop 7).take 4 = ["הוא", "לבדו", "יעשה", "לכם"]) ∧
    (verseOpening = ["הוא","לבדו"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 11).take 4 = ["הוא", "ולא", "מכשיריו", "לבדו"]) ∧
    (exposition.take 3 = ["הוא","ולא","מכשיריו"] ∧ exposition.drop 3 = verseOpening.drop 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheRestrictiveWordsInFestivalPreparation
