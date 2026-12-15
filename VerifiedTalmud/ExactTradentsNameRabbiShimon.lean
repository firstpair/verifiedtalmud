import VerifiedTalmud.Catalog
/-! 43a:10–11. The first flag says the ruling appears unattributed, the second that exact tradents end it with “this is the statement of Rabbi Shimon” (ר״ש, the Tanna shimon-bar-yochai in a mishna, per the project convention). An attributed ruling is not the unattributed mishna that fixes the halakha. One may betroth within three months, and so one acts; marriage itself waits. The first flag says the act is betrothal, the second that it is full marriage. The Hebrew writes ר׳ חייא בר אבין; the catalog entry rav-hiyya-b-avin is assumed to be the same Amora. -/
namespace Talmud.ExactTradentsNameRabbiShimon
open Catalog

def paragraph10 : List String := ["אלא", "משום", "דמסיימי", "בה", "דווקני", "זו", "דברי", "ר\"ש"]
def paragraph11 : List String := ["שלח", "ר'", "חייא", "בר", "אבין", "מארסין", "תוך", "ג'", "וכן", "עושים", "מעשה"]

def words : List String := paragraph10 ++ paragraph11
abbrev authoritative (unattributed preciseAttribution : Bool) : Bool := unattributed && !preciseAttribution
abbrev permittedWithinThree (betrothal fullMarriage : Bool) : Bool := betrothal && !fullMarriage

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 3 = ["זו", "דברי", "ר\"ש"]) else
  if p = «rav-hiyya-b-avin» then decide ((words.drop 9).take 4 = ["ר'", "חייא", "בר", "אבין"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     (words.drop 2).take 6 = ["דמסיימי", "בה", "דווקני", "זו", "דברי", "ר\"ש"]) ∧
    (authoritative u true = false ∧ authoritative true false = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     (words.drop 13).take 6 = ["מארסין", "תוך", "ג'", "וכן", "עושים", "מעשה"]) ∧
    (permittedWithinThree true false = true ∧ permittedWithinThree b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ExactTradentsNameRabbiShimon
