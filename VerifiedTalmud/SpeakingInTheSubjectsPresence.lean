import VerifiedTalmud.Catalog
/-! 15b:27. Fix an otherwise malicious remark. Track charges of malicious speech and impudence in order under the initial claim and the objection. Model the exchange before any broader qualification. Rabba appeals to Rabbi Yosei’s practice in explaining his position. -/
namespace Talmud.SpeakingInTheSubjectsPresence
open Catalog

def words : List String := ["אמר", "רבה", "כל", "מילתא", "דמיתאמרא", "באפי", "מרה", "לית", "בה", "משום", "לישנא", "בישא", "אמר", "ליה", "כל", "שכן", "חוצפא", "ולישנא", "בישא", "אמר", "ליה", "אנא", "כרבי", "יוסי", "סבירא", "לי", "דאמר", "רבי", "יוסי", "מימי", "לא", "אמרתי", "דבר", "וחזרתי", "לאחורי", "אמר"]

abbrev accusation (objector present : Bool) := (!present || objector, present && objector)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 27).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 10 = ["כל", "מילתא", "דמיתאמרא", "באפי", "מרה", "לית", "בה", "משום", "לישנא", "בישא"] ∧
     (words.drop 14).take 5 = ["כל", "שכן", "חוצפא", "ולישנא", "בישא"]) ∧
    (accusation false true = (false,false) ∧ accusation true true = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 21).take 5 = ["אנא", "כרבי", "יוסי", "סבירא", "לי"] ∧
     (words.drop 29).take 6 = ["מימי", "לא", "אמרתי", "דבר", "וחזרתי", "לאחורי"]) ∧
    ((accusation true p).1 ≠ (accusation false p).1 ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SpeakingInTheSubjectsPresence
