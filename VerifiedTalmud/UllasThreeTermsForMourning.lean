import VerifiedTalmud.Catalog
/-! 27b:7. The first definition locates hesped at the heart. The verse immediately following it supplies the related verb. The two pairs associate tipuaḥ with the hand and killus with the foot, in that order. -/
namespace Talmud.UllasThreeTermsForMourning
open Catalog

def words : List String := ["אמר", "עולא", "הספד", "על", "לב", "דכתיב", "(ישעיהו", "לב,", "יב)", "על", "שדים", "סופדים", "טיפוח", "ביד", "קילוס", "ברגל"]

abbrev first180 := (words.drop 2).take 3
abbrev pairs180 := words.drop (words.length-4)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  if p = «isaiah» then decide ((words.drop 6).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 0).take 5 = ["אמר", "עולא", "הספד", "על", "לב"] ∧
     (words.drop 9).take 3 = ["על", "שדים", "סופדים"]) ∧
    (first180 = ["הספד","על","לב"] ∧ "סופדים" ∈ words) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 12).take 4 = ["טיפוח", "ביד", "קילוס", "ברגל"]) ∧
    (pairs180.take 2 = ["טיפוח","ביד"] ∧ pairs180.drop 2 = ["קילוס","ברגל"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UllasThreeTermsForMourning
