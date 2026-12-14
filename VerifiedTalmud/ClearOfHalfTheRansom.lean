import VerifiedTalmud.Catalog
/-! 41b:9–11. The first flag marks an ox that was not forewarned and the second Rabbi Eliezer’s view. He reads “the owner is clear” as exempting him from half the ransom. The flags mark a killing attested by one witness and one known by the owner’s admission. In these cases the ox is not executed, yet ransom is in question. -/
namespace Talmud.ClearOfHalfTheRansom
open Catalog

def paragraph9 : List String := ["ת\"ר", "ובעל", "השור", "נקי", "רבי", "אליעזר", "אומר", "נקי", "מחצי", "כופר"]
def paragraph10 : List String := ["אמר", "לו", "ר'", "עקיבא", "והלא", "הוא", "עצמו", "אין", "משתלם", "אלא", "מגופו", "הביאהו", "לבית", "דין", "וישלם", "לך"]
def paragraph11 : List String := ["אמר", "לו", "רבי", "אליעזר", "כך", "אני", "בעיניך", "שדיני", "בזה", "שחייב", "מיתה", "אין", "דיני", "אלא", "כשהמית", "את", "האדם", "על", "פי", "עד", "אחד", "או", "על", "פי", "בעלים"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev halfRansom (innocuous eliezer : Bool) := innocuous && !eliezer
abbrev ransomWithoutExecution (oneWitness byOwner : Bool) := oneWitness || byOwner

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 13).take 1 = ["עקיבא"]) else
  false

theorem textualCase (i e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 6 = ["רבי", "אליעזר", "אומר", "נקי", "מחצי", "כופר"]) ∧
    (halfRansom i e = true ↔ i = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases e <;> decide

theorem consequence (w o : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 37).take 14 = ["אין", "דיני", "אלא", "כשהמית", "את", "האדם", "על", "פי", "עד", "אחד", "או", "על", "פי", "בעלים"]) ∧
    (ransomWithoutExecution w o = false ↔ w = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases o <;> decide

end Talmud.ClearOfHalfTheRansom
