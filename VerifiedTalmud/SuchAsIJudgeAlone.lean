import VerifiedTalmud.Catalog
/-! 5a:1–2. The flags mark an expert judge, one holding authorization, and the reading that requires it. Rav Naḥman and Rabbi Ḥiyya each said: one such as I, an expert, may judge alone. The flags are as before. Without authorization, the judgment stands only if “such as I” does not require it. -/
namespace Talmud.SuchAsIJudgeAlone
open Catalog

def paragraph1 : List String := ["ואם", "היה", "מומחה", "לרבים", "דן", "אפילו", "יחידי", "אמר", "רב", "נחמן", "כגון", "אנא", "דן", "דיני", "ממונות", "ביחידי", "וכן", "אמר", "ר'", "חייא", "כגון", "אנא", "דן", "דיני", "ממונות", "ביחידי"]
def paragraph2 : List String := ["איבעיא", "להו", "כגון", "אנא", "דגמירנא", "וסבירנא", "ונקיטנא", "רשותא", "אבל", "לא", "נקיט", "רשותא", "דיניה", "לא", "דינא", "או", "דילמא", "אע\"ג", "דלא", "נקיט", "רשותא", "דיניה", "דינא"]

def words : List String := paragraph1 ++ paragraph2
abbrev judgmentStands (expert authorized needsAuthority : Bool) : Bool := expert && (authorized || !needsAuthority)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 7).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 18).take 2 = ["ר'", "חייא"]) else
  false

theorem textualCase (n a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 7).take 9 = ["אמר", "רב", "נחמן", "כגון", "אנא", "דן", "דיני", "ממונות", "ביחידי"]) ∧
    (judgmentStands true true n = true ∧ judgmentStands false a n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases a <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 43).take 6 = ["אע\"ג", "דלא", "נקיט", "רשותא", "דיניה", "דינא"]) ∧
    (judgmentStands true false true = false ∧ judgmentStands true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SuchAsIJudgeAlone
