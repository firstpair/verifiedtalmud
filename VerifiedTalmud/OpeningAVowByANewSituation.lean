import VerifiedTalmud.Catalog
/-! 32b:3–4. The first flag says the view is Rabbi Eliezer’s, the second that the new situation is framed as a condition. Rabbi Eliezer opens a vow by a new situation; the Rabbis forbid it. Even for the Rabbis one may ask about the new situation as a condition: had someone told you the Temple would be destroyed, would you have vowed? -/
namespace Talmud.OpeningAVowByANewSituation
open Catalog

def paragraph3 : List String := ["גמ׳", "אמר", "רבה", "שטפוהו", "רבנן", "לר'", "אליעזר", "ואוקמיה", "בשיטתייהו", "דתנן", "פותחין", "בנולד", "דברי", "ר\"א", "וחכמים", "אוסרין"]
def paragraph4 : List String := ["ואמר", "רבא", "אע\"ג", "דאמור", "רבנן", "אין", "פותחין", "בנולד", "אבל", "פותחין", "בתנאי", "נולד", "ה\"ד", "אמרי", "להון", "אילו", "אתא", "איניש", "ואמר", "לכון", "דחרב", "בהמ\"ק", "מי", "הוה", "נדריתון"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayOpen (eliezerView framedAsCondition : Bool) : Bool := eliezerView || framedAsCondition

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 3 = ["אמר", "רבה", "שטפוהו"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 3 = ["רבנן", "לר'", "אליעזר"]) else
  if p = «rava» then decide ((words.drop 16).take 3 = ["ואמר", "רבא", "אע\"ג"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 6 = ["פותחין", "בנולד", "דברי", "ר\"א", "וחכמים", "אוסרין"]) ∧
    (mayOpen true c = true ∧ mayOpen false false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rava» = true ∧
     (words.drop 24).take 4 = ["אבל", "פותחין", "בתנאי", "נולד"]) ∧
    (mayOpen false true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.OpeningAVowByANewSituation
