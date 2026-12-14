import VerifiedTalmud.Catalog
/-! 157b:5–7. The flags mark the principal and land the seller sold to others. Rav Mesharshiya, citing Rava, brings the baraita: the principal from sold, liened property; the enhancement only from free property. The flags mark a thing already in the world and Rabbi Meir’s view. For Rabbi Meir it can be transferred, so the enhancement is liened. -/
namespace Talmud.EnhancementCollectedFromFreeProperty
open Catalog

def paragraph5 : List String := ["אמר", "רב", "משרשיא", "משמיה", "דרבא", "תא", "שמע", "לשבח", "קרקעות", "כיצד", "הרי", "שמכר", "שדה", "לחבירו", "והשביחה", "ובא", "בעל", "חוב", "וטרפה", "כשהוא", "גובה", "גובה", "את", "הקרן", "מנכסין", "משועבדין", "ואת", "השבח", "מנכסין", "בני", "חורין"]
def paragraph6 : List String := ["ואי", "סלקא", "דעתך", "דאיקני", "קנה", "ומכר", "דאיקני", "קנה", "והוריש", "לא", "משתעבד", "בעל", "חוב", "אמאי", "גובה", "שבחא"]
def paragraph7 : List String := ["הא", "מני", "ר'", "מאיר", "היא", "דאמר", "אדם", "מקנה", "דבר", "שלא", "בא", "לעולם"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev fromLiened (principal soldLand : Bool) := principal || !soldLand
abbrev transferable (inWorld meirView : Bool) := inWorld || meirView

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 0).take 3 = ["אמר", "רב", "משרשיא"]) else
  if p = «rava» then decide ((words.drop 3).take 2 = ["משמיה", "דרבא"]) else
  if p = «rabbi-meir» then decide ((words.drop 50).take 3 = ["מאיר", "היא", "דאמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 21).take 5 = ["גובה", "את", "הקרן", "מנכסין", "משועבדין"]) ∧
    (fromLiened true s = true ∧ fromLiened false true = false ∧ fromLiened false false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 53).take 6 = ["אדם", "מקנה", "דבר", "שלא", "בא", "לעולם"]) ∧
    (transferable false true = true ∧ transferable false false = false ∧ transferable true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.EnhancementCollectedFromFreeProperty
