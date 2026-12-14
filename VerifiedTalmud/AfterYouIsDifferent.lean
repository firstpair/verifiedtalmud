import VerifiedTalmud.Catalog
/-! 136b:10–12. The flags mark that usufruct counts as ownership and that the gift said “after you, to so-and-so”. Without either the property would return to the giver’s heirs. The same flags. A gift worded “after you” is different: the giver meant full ownership, so it does not return to his heirs. -/
namespace Talmud.AfterYouIsDifferent
open Catalog

def paragraph10 : List String := ["ואם", "איתא", "ליורשי", "נותן", "מיבעי", "ליה"]
def paragraph11 : List String := ["אמר", "ליה", "כבר", "תרגמה", "רב", "הושעיא", "בבבל", "אחריך", "שאני", "וכן", "רמי", "רבה", "בר", "רב", "הונא", "קמיה", "דרב", "ואמר", "אחריך", "שאני"]
def paragraph12 : List String := ["והתניא", "יחזרו", "ליורשי", "נותן"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev toGiverHeirs (usufructIsOwnership afterYou : Bool) : Bool := !usufructIsOwnership && !afterYou

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 8).take 4 = ["כבר", "תרגמה", "רב", "הושעיא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 15).take 6 = ["וכן", "רמי", "רבה", "בר", "רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 20).take 3 = ["הונא", "קמיה", "דרב"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 4 = ["ליורשי", "נותן", "מיבעי", "ליה"]) ∧
    (toGiverHeirs false false = true ∧ toGiverHeirs true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (u a : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 2 = ["אחריך", "שאני"]) ∧
    (toGiverHeirs u true = false ∧ (toGiverHeirs u a = true → a = false)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases a <;> decide

end Talmud.AfterYouIsDifferent
