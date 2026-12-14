import VerifiedTalmud.Catalog
/-! 174a:11–12. The flag records that the borrower was sued first. The paragraph treats a person’s property as his guarantor. Let b and g be the times of the claims against the borrower and the guarantor. -/
namespace Talmud.GuarantorNotFirst
open Catalog

def paragraph11 : List String := ["ההוא", "דיינא", "דאחתיה", "למלוה", "לנכסי", "[דלוה]", "מקמי", "דלתבעיה", "ללוה", "סלקיה", "רב", "חנין", "בריה", "דרב", "ייבא"]
def paragraph12 : List String := ["אמר", "רבא", "מאן", "חכים", "למעבד", "כי", "הא", "מילתא", "אי", "לאו", "רב", "חנין", "בריה", "דרב", "ייבא", "קסבר", "נכסיה", "דבר", "איניש", "אינון", "מערבין", "יתיה", "ותנן", "המלוה", "את", "חבירו", "ע\"י", "ערב", "לא", "יפרע", "מן", "הערב", "וקי\"ל", "לא", "יתבע", "ערב", "תחלה"]

def words : List String := paragraph11 ++ paragraph12
abbrev proper (borrowerFirst : Bool) := borrowerFirst

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 15).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 3 = ["מקמי", "דלתבעיה", "ללוה"]) ∧
    (proper b = false ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b g : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 48).take 4 = ["לא", "יתבע", "ערב", "תחלה"]) ∧
    (b < g ↔ ¬ g ≤ b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GuarantorNotFirst
