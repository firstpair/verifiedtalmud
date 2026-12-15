import VerifiedTalmud.Catalog
/-! 24a:7–8. The first flag says the error is shown by a plain fact, the second that it rests on conspiring witnesses. Abaye suggests the case is one where the supposed victim walked in on his own feet, a plain fact, not refuted witnesses. The parallel is one where the piece of fat was identified as permitted after he set the offering aside; not where witnesses were refuted. -/
namespace Talmud.VictimWalkedInOnHisOwnFeet
open Catalog

def paragraph7 : List String := ["א\"ל", "אביי", "ודלמא", "שור", "הנסקל", "ה\"ד", "כגון", "שבא", "הרוג", "ברגליו"]
def paragraph8 : List String := ["ודכוותיה", "גבי", "אשם", "תלוי", "כגון", "דהוכרה", "חתיכה", "אבל", "היכא", "דאפרשיה", "לאשם", "תלוי", "ע\"פ", "עדים", "לא"]

def words : List String := paragraph7 ++ paragraph8
abbrev settledByFact (factual byWitnesses : Bool) : Bool := factual && !byWitnesses

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 4 = ["כגון", "שבא", "הרוג", "ברגליו"]) ∧
    (settledByFact true w = !w ∧ settledByFact false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 14).take 3 = ["כגון", "דהוכרה", "חתיכה"]) ∧
    (settledByFact true false = true ∧ settledByFact true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VictimWalkedInOnHisOwnFeet
