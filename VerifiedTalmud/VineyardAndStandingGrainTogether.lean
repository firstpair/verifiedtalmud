import VerifiedTalmud.Catalog
/-! 87b:7–8. The vineyard is special for olelot and standing grain for ḥalla, so each refutes the other; the derivation stands only from the two together. The flags mark using the vineyard and using the grain. Both grow from the ground and the laborer eats at the completion of the work, so every such crop is eaten by the laborer then; the flags mark growth from the ground and the time of completion. -/
namespace Talmud.VineyardAndStandingGrainTogether
open Catalog

def paragraph7 : List String := ["איכא", "למיפרך", "מה", "לקמה", "שכן", "חייבת", "בחלה", "כרם", "יוכיח", "מה", "לכרם", "שכן", "חייב", "בעוללות", "קמה", "תוכיח"]
def paragraph8 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שכן", "דבר", "שגידולי", "קרקע", "ובשעת", "גמר", "מלאכה", "פועל", "אוכל", "בו", "אף", "כל", "דבר", "שגידולי", "קרקע", "בשעת", "גמר", "מלאכה", "פועל", "אוכל", "בו"]

def words : List String := paragraph7 ++ paragraph8
abbrev derivable (fromVineyard fromGrain : Bool) : Bool := fromVineyard && fromGrain
abbrev eats (fromGround atCompletion : Bool) : Bool := fromGround && atCompletion

theorem textualCase (v g : Bool) :
    ((words.drop 7).take 2 = ["כרם", "יוכיח"]) ∧
    (derivable true true = true ∧ derivable v false = false ∧ derivable false g = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases g <;> decide

theorem consequence (f : Bool) :
    ((words.drop 23).take 3 = ["הצד", "השוה", "שבהן"]) ∧
    (eats true true = true ∧ eats f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.VineyardAndStandingGrainTogether
