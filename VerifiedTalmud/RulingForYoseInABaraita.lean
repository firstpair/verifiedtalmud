import VerifiedTalmud.Catalog
/-! 47b:1–3. The general rule that the halakha follows Rabbi Yosei against Rabbi Yehuda is known for disputes in a mishna. The first flag says the dispute is in a mishna, the second that a specific ruling was stated; a mishna dispute is covered either way. One might have limited the general rule to the Mishna; this dispute, about Yosef the priest who went to his teacher in Sidon, is in a baraita, so it needed an explicit ruling. Without either condition the rule would not be known. -/
namespace Talmud.RulingForYoseInABaraita
open Catalog

def paragraph1 : List String := ["שאין", "מן", "הכל", "זוכה", "אדם", "ללמוד", "ואמר", "ר'", "יוסי", "מעשה", "ביוסף", "הכהן", "שהלך", "אצל", "רבו", "לצידן", "ללמוד", "תורה"]
def paragraph2 : List String := ["ואמר", "ר'", "יוחנן", "הלכה", "כרבי", "יוסי", "ולמה", "לי", "והא", "אמרת", "רבי", "יהודה", "ור'", "יוסי", "הלכה", "כר'", "יוסי"]
def paragraph3 : List String := ["אמר", "אביי", "איצטריך", "סד\"א", "הני", "מילי", "במתני'", "אבל", "בברייתא", "אימא", "לא", "קמ\"ל"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev ruleKnown (inMishna statedExplicitly : Bool) : Bool := inMishna || statedExplicitly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 4 = ["ואמר", "ר'", "יוסי", "מעשה"]) else
  if p = «joseph-the-priest» then decide ((words.drop 10).take 2 = ["ביוסף", "הכהן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 4 = ["ואמר", "ר'", "יוחנן", "הלכה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 4 = ["והא", "אמרת", "רבי", "יהודה"]) else
  if p = «abaye» then decide ((words.drop 35).take 3 = ["אמר", "אביי", "איצטריך"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «joseph-the-priest» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 18).take 6 = ["ואמר", "ר'", "יוחנן", "הלכה", "כרבי", "יוסי"]) ∧
    (ruleKnown true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «joseph-the-priest» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 39).take 7 = ["הני", "מילי", "במתני'", "אבל", "בברייתא", "אימא", "לא"]) ∧
    (ruleKnown m true = true ∧ ruleKnown false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RulingForYoseInABaraita
