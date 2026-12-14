import VerifiedTalmud.Catalog
/-! 2b:16. The first flag marks a fine and the second an admission. Rabbi Akiva, abbreviated here, is not linked. The first flag marks that the witnesses performed an act and the second that they pay. They pay without having acted, so the payment is a penalty. Rav Naḥman offers a parallel proof. -/
namespace Talmud.ConspiringWitnessesPayAFine
open Catalog

def words : List String := ["משום", "ר\"ע", "אמרו", "וכו':", "מאי", "טעמא", "דר\"ע", "קסבר", "קנסא", "הוא", "וקנס", "אין", "משלם", "ע\"פ", "עצמו", "אמר", "רבה", "תדע", "שהרי", "לא", "עשו", "מעשה", "[ונהרגים]", "ומשלמין", "אמר", "רב", "נחמן", "תדע", "שהרי", "ממון", "ביד", "בעלים", "ומשלמים"]

abbrev paysOnAdmission (isFine admits : Bool) := !isFine && admits
abbrev isPenalty (didAct pays : Bool) := !didAct && pays

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 15).take 3 = ["אמר", "רבה", "תדע"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 24).take 4 = ["אמר", "רב", "נחמן", "תדע"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 10).take 5 = ["וקנס", "אין", "משלם", "ע\"פ", "עצמו"]) ∧
    (paysOnAdmission true a = false ∧ paysOnAdmission false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 18).take 6 = ["שהרי", "לא", "עשו", "מעשה", "[ונהרגים]", "ומשלמין"]) ∧
    (isPenalty false p = p ∧ isPenalty true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ConspiringWitnessesPayAFine
