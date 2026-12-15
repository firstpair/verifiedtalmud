import VerifiedTalmud.Catalog
/-! 108b:5–6. Assume sale to the existing mortgagee. The reported proximity rationale supplies its own exception. Outside the mortgage case test only distance and quality improvements described here. -/
namespace Talmud.MortgageAndReplacementFieldExceptions
open Catalog

def paragraph5 : List String := ["משכנתא", "לית", "בה", "משום", "דינא", "דבר", "מצרא", "דאמר", "רב", "אשי", "אמרו", "לי", "סבי", "דמתא", "מחסיא", "מאי", "משכנתא", "דשכונה", "גביה", "מאי", "נפקא", "מינה", "לדינא", "דבר", "מצרא"]
def paragraph6 : List String := ["למכור", "ברחוק", "ולגאול", "בקרוב", "ברע", "ולגאול", "ביפה", "לית", "בה", "משום", "דינא", "דבר", "מצרא"]

def words : List String := paragraph5 ++ paragraph6
abbrev exempt (mortgagee nearer better : Bool) := mortgagee || nearer || better

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 8).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (n b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 7 = ["משכנתא", "לית", "בה", "משום", "דינא", "דבר", "מצרא"] ∧
     (words.drop 7).take 8 = ["דאמר", "רב", "אשי", "אמרו", "לי", "סבי", "דמתא", "מחסיא"]) ∧
    (exempt true n b = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases b <;> decide

theorem consequence (n b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 25).take 13 = ["למכור", "ברחוק", "ולגאול", "בקרוב", "ברע", "ולגאול", "ביפה", "לית", "בה", "משום", "דינא", "דבר", "מצרא"]) ∧
    (exempt false n b = false ↔ n = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases b <;> decide

end Talmud.MortgageAndReplacementFieldExceptions
