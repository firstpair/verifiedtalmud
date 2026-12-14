import VerifiedTalmud.Catalog
/-! 42b:1. The first flag marks that the second act is entering a tent with a corpse rather than touching one, the second that he is already impure. Impurity and entering are separate warnings, so entering always brings its own liability. Impurity after impurity does not bring a second liability, since he is already impure. -/
namespace Talmud.NaziriteImpurityAndEntering
open Catalog

def words : List String := ["גמ׳", "איתמר", "אמר", "רבה", "אמר", "רב", "הונא", "מקרא", "מלא", "דבר", "הכתוב", "(במדבר", "ו,", "ז)", "לא", "יטמא", "כשהוא", "אומר", "(במדבר", "ו,", "ו)", "לא", "יבא", "להזהירו", "על", "הטומאה", "להזהירו", "על", "הביאה", "אבל", "טומאה", "וטומאה", "לא"]

abbrev separateLiability (secondIsEntering alreadyImpure : Bool) := secondIsEntering || !alreadyImpure

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 2).take 3 = ["אמר", "רבה", "אמר"]) else
  if p = «rav-huna» then decide ((words.drop 5).take 3 = ["רב", "הונא", "מקרא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 23).take 6 = ["להזהירו", "על", "הטומאה", "להזהירו", "על", "הביאה"]) ∧
    (separateLiability true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 29).take 4 = ["אבל", "טומאה", "וטומאה", "לא"]) ∧
    (separateLiability false true = false ∧ separateLiability false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NaziriteImpurityAndEntering
