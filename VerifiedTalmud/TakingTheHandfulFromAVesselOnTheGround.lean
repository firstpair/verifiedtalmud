import VerifiedTalmud.Catalog
/-! 7b:4–5. The first flag marks a vessel on the ground and the second a precedent in the Temple service. Rava cites the removal of the frankincense bowls as precedent. The first flag marks learning from blood and the second learning from the meal offering. Rava asked which source applies and resolved that it is learned from blood. -/
namespace Talmud.TakingTheHandfulFromAVesselOnTheGround
open Catalog

def paragraph4 : List String := ["אמר", "רבא", "פשיטא", "לי", "קומץ", "מכלי", "שעל", "גבי", "קרקע", "שכן", "מצינו", "בסילוק", "בזיכין", "מקדשין", "מנחה", "בכלי", "שעל", "גבי", "קרקע", "שכן", "מצינו", "בסידור", "בזיכין"]
def paragraph5 : List String := ["בעי", "רבא", "קידוש", "קומץ", "מאי", "ממנחה", "ילפינן", "לה", "או", "מדם", "ילפינן", "לה", "הדר", "פשטה", "מדם", "ילפינן", "לה"]

def words : List String := paragraph4 ++ paragraph5
abbrev allowed (onGround hasPrecedent : Bool) := !onGround || hasPrecedent
abbrev learnedFrom (fromBlood fromMeal : Bool) := fromBlood && !fromMeal

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 9 = ["קומץ", "מכלי", "שעל", "גבי", "קרקע", "שכן", "מצינו", "בסילוק", "בזיכין"]) ∧
    (allowed true p = p ∧ allowed false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 35).take 5 = ["הדר", "פשטה", "מדם", "ילפינן", "לה"]) ∧
    (learnedFrom true m = !m ∧ learnedFrom false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TakingTheHandfulFromAVesselOnTheGround
