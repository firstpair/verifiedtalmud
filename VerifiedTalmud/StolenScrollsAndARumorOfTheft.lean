import VerifiedTalmud.Catalog
/-! 114b:28–29. The flags mark a rumor of theft in the city and the purchaser’s oath on what he paid. With both, the owner pays that sum and takes his property. The flags mark the rumor and the possibility that the owner sold the items and spread the rumor himself. A rumor proves theft only if the owner could not have started it; the Gemara goes on to answer the doubt. -/
namespace Talmud.StolenScrollsAndARumorOfTheft
open Catalog

def paragraph28 : List String := ["מתני׳", "המכיר", "כליו", "וספריו", "ביד", "אחר", "ויצא", "לו", "שם", "גניבה", "בעיר", "ישבע", "לו", "לוקח", "כמה", "נתן", "ויטול", "ואם", "לאו", "לאו", "כל", "המנו", "שאני", "אומר", "מכרן", "לאחר", "ולקחן", "זה", "הימנו:"]
def paragraph29 : List String := ["גמ׳", "וכי", "יצא", "לו", "שם", "גניבה", "בעיר", "מאי", "הוי", "ליחוש", "דילמא", "זבנינהו", "והוא", "ניהו", "קא", "מפיק", "שמא"]

def words : List String := paragraph28 ++ paragraph29
abbrev ownerRepays (rumor sworn : Bool) : Bool := rumor && sworn
abbrev rumorDecides (rumor ownerMayFake : Bool) : Bool := rumor && !ownerMayFake

theorem textualCase (r s : Bool) :
    ((words.drop 11).take 6 = ["ישבע", "לו", "לוקח", "כמה", "נתן", "ויטול"]) ∧
    (ownerRepays r s = true ↔ r = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (f : Bool) :
    ((words.drop 38).take 8 = ["ליחוש", "דילמא", "זבנינהו", "והוא", "ניהו", "קא", "מפיק", "שמא"]) ∧
    (rumorDecides true true = false ∧ (rumorDecides true f = true ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.StolenScrollsAndARumorOfTheft
