import VerifiedTalmud.Catalog
/-! 41b:12, 41b:13. In Rabbi Eliezer’s answer to Rabbi Akiva the ox survives. Consider only two possible obstacles to collecting from it, condemnation and exemption through admission of a fine. On the atonement reading admission alone leaves a possible charge for the verse to exclude. This establishes the need for the exclusion within the argument, without imposing half ransom. -/
namespace Talmud.AdmissionAndHalfRansom
open Catalog

def paragraph12 : List String := ["על", "פי", "בעלים", "מודה", "בקנס", "הוא"]
def paragraph13 : List String := ["קסבר", "כופרא", "כפרה"]
def context41bp11 : List String := ["אמר", "לו", "רבי", "אליעזר", "כך", "אני", "בעיניך", "שדיני", "בזה", "שחייב", "מיתה", "אין", "דיני", "אלא", "כשהמית", "את", "האדם", "על", "פי", "עד", "אחד", "או", "על", "פי", "בעלים"]
def context41bp10 : List String := ["אמר", "לו", "ר'", "עקיבא", "והלא", "הוא", "עצמו", "אין", "משתלם", "אלא", "מגופו", "הביאהו", "לבית", "דין", "וישלם", "לך"]
def words : List String := paragraph12 ++ paragraph13

def needsExclusion (admission fine condemned : Bool) := !condemned && !(admission && fine)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context41bp11.drop 0).take 4 = ["אמר", "לו", "רבי", "אליעזר"]) else
  if p = «rabbi-akiva» then decide ((context41bp10.drop 0).take 4 = ["אמר", "לו", "ר'", "עקיבא"]) else
  false

theorem fine (admitted : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (context41bp11.drop 17).take 8 = ["על", "פי", "עד", "אחד", "או", "על", "פי", "בעלים"] ∧
     (words.drop 0).take 6 = ["על", "פי", "בעלים", "מודה", "בקנס", "הוא"]) ∧
    (needsExclusion admitted true false = true ↔ admitted = false) := by
  refine ⟨by decide, ?_⟩
  cases admitted <;> decide

theorem atonement (condemned : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 3 = ["קסבר", "כופרא", "כפרה"]) ∧
    ((needsExclusion true false condemned ≠ needsExclusion true true condemned ↔ condemned = false) ∧ needsExclusion true false condemned = needsExclusion false false condemned) := by
  refine ⟨by decide, ?_⟩
  cases condemned <;> decide

end Talmud.AdmissionAndHalfRansom
