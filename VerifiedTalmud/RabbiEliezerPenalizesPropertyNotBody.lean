import VerifiedTalmud.Catalog
/-! 34b:3–4. The first flag says the penalty touches his property (the blemished firstborn), the second that the view is Rabbi Eliezer’s. He penalizes for property, not for what affects the body (the excised leprous mark). No one is likely to repeat an injury to his own body, so there is no need to penalize; a ruling about the body is never a penalty on either view. -/
namespace Talmud.RabbiEliezerPenalizesPropertyNotBody
open Catalog

def paragraph3 : List String := ["רבה", "ורב", "יוסף", "דאמרי", "תרווייהו", "כי", "קניס", "ר'", "אליעזר", "בממונו", "בגופו", "לא", "קניס"]
def paragraph4 : List String := ["ממונו", "איכא", "למימר", "דאתי", "למיעבד", "גופו", "מי", "איכא", "למימר", "דאתי", "למיעבד"]

def words : List String := paragraph3 ++ paragraph4
abbrev penalized (concernsProperty eliezerView : Bool) : Bool := concernsProperty && eliezerView

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 3 = ["רבה", "ורב", "יוסף"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["רבה", "ורב", "יוסף"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 3 = ["קניס", "ר'", "אליעזר"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 8 = ["כי", "קניס", "ר'", "אליעזר", "בממונו", "בגופו", "לא", "קניס"]) ∧
    (penalized true true = true ∧ penalized false true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 18).take 6 = ["גופו", "מי", "איכא", "למימר", "דאתי", "למיעבד"]) ∧
    (penalized false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RabbiEliezerPenalizesPropertyNotBody
