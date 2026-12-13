import VerifiedTalmud.Catalog
/-! 139a:18. Rabbi Tarfon supplies a lenient opinion about hops in a vineyard. In the proposed reply to these questioners, the audience qualification can still prevent sending that answer. A rule looking solely at the availability of a lenient ruling differs from the account of what to tell this audience exactly when such a ruling exists and the audience qualification fails. -/
namespace Talmud.HopsAndTheDiasporaQuestion
open Catalog

def words : List String := ["כשותא", "בכרמא", "עירבובא", "ולישלח", "להו", "כדר\"ט", "דתניא", "כישות", "ר'", "טרפון", "אומר", "אין", "כלאים", "בכרם", "וחכמים", "אומרים", "כלאים", "בכרם", "וקי\"ל", "כל", "המיקל", "בארץ", "הלכה", "כמותו", "בחו\"ל", "לפי", "שאינן", "בני", "תורה"]

def response (lenientAvailable knowledgeable : Bool) := lenientAvailable && knowledgeable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 9).take 1 = ["טרפון"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 9).take 5 = ["טרפון", "אומר", "אין", "כלאים", "בכרם"] ∧
     (words.drop 19).take 6 = ["כל", "המיקל", "בארץ", "הלכה", "כמותו", "בחו\"ל"] ∧
     (words.drop 25).take 4 = ["לפי", "שאינן", "בני", "תורה"]) ∧
    (response true k = k ∧ response false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (l k : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 3).take 2 = ["ולישלח", "להו"] ∧
     (words.drop 25).take 4 = ["לפי", "שאינן", "בני", "תורה"]) ∧
    (response l k ≠ l ↔ l = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases k <;> decide

end Talmud.HopsAndTheDiasporaQuestion
