import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OnsetChallenge
open Catalog

/- SOURCE: Yevamot 110a:11–14.
MODELING: Rava proposes distinguishing an original condition from a later loss of hearing. Abaye challenges the original case. Keep the proposal conditional. -/

def onsetChallenge (p : Person) (fromStart : Prop) (requiresReading : Prop) := p=rava ∧ (fromStart ∨ ¬requiresReading)

def attribution11 : List String := ["אמר", "רב", "גידל", "אמר", "רב", "אביאה", "רבא", "אמר", "אפילו", "תימא", "אחליצה", "כאן", "בחרשת", "מעיקרא", "כאן", "בפקחת", "ואח\"כ", "נתחרשה"]
def attribution13 : List String := ["איתיביה", "אביי", "וחרשת", "מעיקרא", "בת", "חליצה", "היא", "והתנן", "שני", "אחין", "אחד", "פקח", "ואחד", "חרש", "נשואין", "לשתי", "נכריות", "אחת", "פקחת", "ואחת", "חרשת", "מת", "חרש", "בעל", "חרשת", "מה", "יעשה", "פקח", "בעל", "פקחת", "כונס", "ואם", "רצה", "להוציא", "יוציא"]

def participant (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((attribution11.drop 0).take 3 = ["אמר", "רב", "גידל"]) else
  if p = «rav» then decide ((attribution11.drop 3).take 3 = ["אמר", "רב", "אביאה"]) else
  if p = «abaye» then decide ((attribution13.drop 0).take 2 = ["איתיביה", "אביי"]) else
  false

theorem criterion (requiresReading : Prop) : (participant «rav-giddel» = true ∧
     participant «rav» = true ∧
     participant «abaye» = true) ∧
    (onsetChallenge rava True requiresReading ∧ ¬onsetChallenge rava False requiresReading ↔ requiresReading) := by
  refine ⟨by decide, ?_⟩
  unfold onsetChallenge at *
  grind

theorem consequence (requiresReading : Prop) : (participant «rav-giddel» = true ∧
     participant «rav» = true ∧
     participant «abaye» = true) ∧
    (onsetChallenge rava True requiresReading ∧ (onsetChallenge rava False requiresReading ↔ ¬requiresReading)) := by
  refine ⟨by decide, ?_⟩
  unfold onsetChallenge at *
  grind

end Talmud.OnsetChallenge
