import VerifiedTalmud.Catalog
/-! 112a:5–6. The first flag marks adult heirs. Rava emends the baraita, since ignorance alone would not exempt them. -/
namespace Talmud.HeirsWhoKnowTheAccounts
open Catalog

def paragraph5 : List String := ["ת\"ר", "הגוזל", "ומאכיל", "את", "בניו", "פטורין", "מלשלם", "הניח", "לפניהם", "גדולים", "חייבין", "לשלם", "קטנים", "פטורין", "מלשלם", "ואם", "אמרו", "גדולים", "אין", "אנו", "יודעין", "חשבונות", "שחשב", "אבינו", "עמך", "פטורין"]
def paragraph6 : List String := ["משום", "דאמרי", "אין", "אנו", "יודעין", "פטורים", "אמר", "רבא", "הכי", "קאמר", "גדולים", "שאמרו", "יודעים", "אנו", "חשבונות", "שחשב", "אבינו", "עמך", "ולא", "פש", "לך", "גביה", "ולא", "מידי", "פטורין"]

def words : List String := paragraph5 ++ paragraph6
abbrev exempt (adult knowsAccountsSettled : Bool) := !adult || knowsAccountsSettled

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 32).take 3 = ["אמר", "רבא", "הכי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 6 = ["גדולים", "חייבין", "לשלם", "קטנים", "פטורין", "מלשלם"]) ∧
    (exempt a false = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (k : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 38).take 13 = ["יודעים", "אנו", "חשבונות", "שחשב", "אבינו", "עמך", "ולא", "פש", "לך", "גביה", "ולא", "מידי", "פטורין"]) ∧
    (exempt true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.HeirsWhoKnowTheAccounts
