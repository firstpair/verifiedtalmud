import VerifiedTalmud.Catalog
/-! 53b:3–4. If someone asked the people of Judea, who are precise in language, whether the mishna reads me’abberin with alef or ayin, they would know. The first flag is that they were asked; the second that they are precise. Some teach it with alef and some with ayin; both readings stand. -/
namespace Talmud.ThePreciseSpeechOfJudea
open Catalog

def paragraph3 : List String := ["א\"ר", "אבא", "אי", "איכא", "דמשאיל", "להו", "לבני", "יהודה", "דדייקי", "לשני", "מאברין", "תנן", "או", "מעברין", "תנן", "אכוזו", "תנן", "או", "עכוזו", "תנן", "ידעי"]
def paragraph4 : List String := ["שאילינהו", "ואמרי", "ליה", "איכא", "דתני", "מאברין", "ואיכא", "דתני", "מעברין", "איכא", "דתני", "אכוזו", "ואיכא", "דתני", "עכוזו"]

def words : List String := paragraph3 ++ paragraph4
abbrev wouldKnow (asked precise : Bool) := asked && precise
abbrev accepted (withAlef withAyin : Bool) := withAlef || withAyin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 0).take 2 = ["א\"ר", "אבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 2).take 8 = ["אי", "איכא", "דמשאיל", "להו", "לבני", "יהודה", "דדייקי", "לשני"]) ∧
    (wouldKnow true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 24).take 6 = ["איכא", "דתני", "מאברין", "ואיכא", "דתני", "מעברין"]) ∧
    (accepted a true = true ∧ accepted true b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ThePreciseSpeechOfJudea
