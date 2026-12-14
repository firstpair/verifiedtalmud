import VerifiedTalmud.Catalog
/-! 6b:3–4. The first flag says the court weeded the field, the second that the uprooted plants fed the owner’s animals. Casting the plants on the roads removed only the second benefit; the owner still gained from the weeding, so the Sages finally declared the whole field ownerless. When the court both weeded and fed the animals, the owners had two joys, weeding and feed. The passage names no one. -/
namespace Talmud.CourtWeedingDiverseKinds
open Catalog

def paragraph3 : List String := ["דתניא", "בראשונה", "היו", "עוקרין", "ומשליכין", "לפני", "בהמתן", "והיו", "בעלי", "בתים", "שמחין", "שתי", "שמחות", "אחת", "שמנכשין", "להם", "שדותיהן", "ואחת", "שמשליכין", "לפני", "בהמתם"]
def paragraph4 : List String := ["התקינו", "שיהו", "עוקרין", "ומשליכין", "על", "הדרכים", "ועדיין", "היו", "שמחין", "שמחה", "גדולה", "שמנכשין", "שדותיהן", "התקינו", "שיהו", "מפקירין", "כל", "השדה", "כולה:"]

def words : List String := paragraph3 ++ paragraph4
abbrev ownerGains (weeded fedToAnimals : Bool) := weeded || fedToAnimals
abbrev joys (weeded fedToAnimals : Bool) : Nat := (if weeded then 1 else 0) + (if fedToAnimals then 1 else 0)

theorem textualCase (w f : Bool) :
    ((words.drop 10).take 3 = ["שמחין", "שתי", "שמחות"]) ∧
    (ownerGains w f = false ↔ w = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases f <;> decide

theorem consequence  :
    ((words.drop 13).take 8 = ["אחת", "שמנכשין", "להם", "שדותיהן", "ואחת", "שמשליכין", "לפני", "בהמתם"]) ∧
    (joys true true = 2 ∧ joys true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CourtWeedingDiverseKinds
