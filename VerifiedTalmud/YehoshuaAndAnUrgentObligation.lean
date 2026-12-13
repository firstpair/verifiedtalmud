import VerifiedTalmud.Catalog
/-! 34a:5–6. The first objection assumes the exemption for an error in performing a commandment without a further condition. Adding the time pressure required by the reply changes the answer only in a nonurgent case involving such an error. The initial proposal assigns Rabbi Meir’s ruling to Rabbi Eliezer. When urgency is absent, both the absence of this exemption and the narrower reading of Rabbi Yehoshua predict no exemption, even given an error. -/
namespace Talmud.YehoshuaAndAnUrgentObligation
open Catalog

def paragraph5 : List String := ["ור\"מ", "אליבא", "דמאן", "אי", "אליבא", "דרבי", "יהושע", "האמר", "טעה", "בדבר", "מצוה", "פטור", "אלא", "אליבא", "דרבי", "אליעזר"]
def paragraph6 : List String := ["איבעית", "אימא", "לעולם", "אליבא", "דרבי", "יהושע", "כי", "קאמר", "רבי", "יהושע", "טעה", "בדבר", "מצוה", "פטור", "הנ\"מ", "גבי", "תינוקות", "דזמנו", "בהול", "אבל", "האי", "כיון", "דאין", "זמנו", "בהול", "לא"]

def words : List String := paragraph5 ++ paragraph6
def limited (mistake urgent : Bool) := mistake && urgent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 1 = ["ור\"מ"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 5).take 2 = ["דרבי", "יהושע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 14).take 2 = ["דרבי", "אליעזר"]) else
  false

theorem textualCase (m u : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 4 = ["טעה", "בדבר", "מצוה", "פטור"] ∧
     (words.drop 30).take 5 = ["הנ\"מ", "גבי", "תינוקות", "דזמנו", "בהול"]) ∧
    (limited m u ≠ m ↔ m = true ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases u <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 4 = ["אלא", "אליבא", "דרבי", "אליעזר"] ∧
     (words.drop 16).take 6 = ["איבעית", "אימא", "לעולם", "אליבא", "דרבי", "יהושע"] ∧
     (words.drop 35).take 7 = ["אבל", "האי", "כיון", "דאין", "זמנו", "בהול", "לא"]) ∧
    (limited m false = false ∧ limited true false = limited false false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.YehoshuaAndAnUrgentObligation
