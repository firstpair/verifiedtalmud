import VerifiedTalmud.Catalog
/-! 63b:1–3. Rav Sheshet opens the objection at 63a:12. Flags represent possible restrictions on Sabbatical produce, tithes and libation wine. Use the objection at the point of later payment. Hold the other two risks fixed without assuming the argument is final. -/
namespace Talmud.ASetCoinOrAPromiseToReimburse
open Catalog

def paragraph1 : List String := ["לא", "משום", "שביעית", "ולא", "משום", "מעשר", "ולא", "משום", "יין", "נסך"]
def paragraph2 : List String := ["ואם", "אמר", "להם", "צאו", "ואכלו", "ואני", "פורע", "צאו", "ושתו", "ואני", "פורע", "חושש", "משום", "שביעית", "ומשום", "מעשר", "ומשום", "יין", "נסך"]
def paragraph3 : List String := ["אלמא", "כי", "קא", "פרע", "דמי", "איסור", "קא", "פרע", "הכא", "נמי", "כי", "קא", "פרע", "דמי", "איסורא", "קא", "פרע"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def context63ap12 : List String := ["מתיב", "רב", "ששת", "אומר", "אדם", "לחמריו", "ולפועליו", "לכו", "ואכלו", "בדינר", "זה", "צאו", "ושתו", "בדינר", "זה", "ואינו", "חושש"]
abbrev concern1986 (promise produce tithe wine : Bool) := promise && (produce || tithe || wine)
def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((context63ap12.drop 1).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (s t w : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 10 = ["לא", "משום", "שביעית", "ולא", "משום", "מעשר", "ולא", "משום", "יין", "נסך"] ∧
     (words.drop 10).take 7 = ["ואם", "אמר", "להם", "צאו", "ואכלו", "ואני", "פורע"]) ∧
    (concern1986 true s t w ≠ concern1986 false s t w ↔ s = true ∨ t = true ∨ w = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> cases w <;> decide

theorem consequence (p t w : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 29).take 17 = ["אלמא", "כי", "קא", "פרע", "דמי", "איסור", "קא", "פרע", "הכא", "נמי", "כי", "קא", "פרע", "דמי", "איסורא", "קא", "פרע"]) ∧
    (concern1986 p true t w ≠ concern1986 p false t w ↔ p = true ∧ t = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> cases w <;> decide

end Talmud.ASetCoinOrAPromiseToReimburse
