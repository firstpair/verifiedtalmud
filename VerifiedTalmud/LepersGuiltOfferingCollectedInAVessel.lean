import VerifiedTalmud.Catalog
/-! 47b:1–3. Missing even one placement disqualifies; pouring the remainder at the western base is not indispensable. The number counts missed placements; the flag marks the remainder poured. The Gemara had suggested the leper’s guilt offering is collected by hand, but the later mishna says its blood is collected in a service vessel in the north. The flags mark the leper’s guilt offering and the later mishna. -/
namespace Talmud.LepersGuiltOfferingCollectedInAVessel
open Catalog

def paragraph1 : List String := ["מתנה", "אחת", "מהן", "מעכבת", "שירי", "הדם", "היה", "שופך", "על", "יסוד", "מערבי", "של", "מזבח", "החיצון", "ואם", "לא", "נתן", "לא", "עיכב", "אלו", "ואלו", "נשרפין", "אבית", "הדשן:"]
def paragraph2 : List String := ["גמ׳", "וניתני", "נמי", "וקיבול", "דמן", "בכלי", "שרת", "בצפון", "כיון", "דאיכא", "אשם", "מצורע", "דקיבול", "דמו", "ביד", "הוא", "שייריה"]
def paragraph3 : List String := ["ולא", "והא", "קתני", "לה", "לקמן", "אשם", "נזיר", "ואשם", "מצורע", "שחיטתן", "בצפון", "וקבול", "דמן", "בכלי", "שרת", "בצפון"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev valid (missed : Nat) (remainderPoured : Bool) : Bool := missed == 0
abbrev vesselRequired (leperGuilt mishnaLater : Bool) : Bool := !leperGuilt || mishnaLater

theorem textualCase  :
    ((words.drop 0).take 4 = ["מתנה", "אחת", "מהן", "מעכבת"]) ∧
    (valid 1 true = false ∧ valid 0 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    ((words.drop 46).take 11 = ["אשם", "נזיר", "ואשם", "מצורע", "שחיטתן", "בצפון", "וקבול", "דמן", "בכלי", "שרת", "בצפון"]) ∧
    (vesselRequired true true = true ∧ vesselRequired false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.LepersGuiltOfferingCollectedInAVessel
