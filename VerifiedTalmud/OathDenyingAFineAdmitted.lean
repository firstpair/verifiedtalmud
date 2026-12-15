import VerifiedTalmud.Catalog
/-! 42a:4–5. The first flag marks that the oath also denied the payments for shame and blemish, which one pays on one’s own admission; the second Rabbi Shimon’s view. The first tanna holds him liable. The flags are as before. ר"ש in the Mishnah is read as Rabbi Shimon bar Yoḥai. He exempts him, since one does not pay a fine on one’s own admission; the Rabbis answer that he does pay shame and blemish on his own admission. -/
namespace Talmud.OathDenyingAFineAdmitted
open Catalog

def paragraph4 : List String := ["תנן", "התם", "אנסת", "ופיתית", "את", "בתי", "והוא", "אומר", "לא", "אנסתי", "ולא", "פיתיתי", "משביעך", "אני", "ואמר", "אמן", "ואח\"כ", "הודה", "חייב"]
def paragraph5 : List String := ["ר\"ש", "פוטר", "שאינו", "משלם", "קנס", "ע\"פ", "עצמו", "אמרו", "לו", "אע\"פ", "שאינו", "משלם", "קנס", "ע\"פ", "עצמו", "אבל", "משלם", "בושת", "ופגם", "ע\"פ", "עצמו"]

def words : List String := paragraph4 ++ paragraph5
abbrev oathLiable (countsShameAndBlemish followsShimon : Bool) : Bool := countsShameAndBlemish && !followsShimon

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 19).take 2 = ["ר\"ש", "פוטר"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 7 = ["משביעך", "אני", "ואמר", "אמן", "ואח\"כ", "הודה", "חייב"]) ∧
    (oathLiable true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 5 = ["ר\"ש", "פוטר", "שאינו", "משלם", "קנס"]) ∧
    (oathLiable c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.OathDenyingAFineAdmitted
