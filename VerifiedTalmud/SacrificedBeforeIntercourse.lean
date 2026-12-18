import VerifiedTalmud.Catalog
/-! 29b:1. Rabbi Elazar answers at 29a:19. Times are measured in whole units. The status of payment attaches only to what was still hers when intercourse took place. If ownership passed before the offering and the offering preceded intercourse, she could offer it and it was not payment. -/
namespace Talmud.SacrificedBeforeIntercourse
open Catalog

def words : List String := ["שקדמה", "והקריבתו", "היכי", "דמי", "אי", "נימא", "דאקניה", "ניהליה", "לאלתר", "פשיטא", "דמותר", "דעד", "כאן", "לא", "בא", "עליה"]

def context29ap19 : List String := ["אלא", "הכי", "קתני", "נתן", "לה", "ואח\"כ", "בא", "עליה", "בא", "עליה", "ואח\"כ", "נתן", "לה", "אתננה", "מותר", "וליחול", "עליה", "אתנן", "למפרע", "אמר", "רבי", "אלעזר"]
abbrev payment2173 (offered intercourse : Nat) : Prop := intercourse ≤ offered
abbrev owns2173 (transfer offered : Nat) : Prop := transfer ≤ offered
def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context29ap19.drop 20).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (o i : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 2 = ["שקדמה", "והקריבתו"]) ∧
    (o < i → ¬ payment2173 o i) := by
  refine ⟨by decide, ?_⟩
  unfold payment2173
  omega

theorem consequence (t o i : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 4).take 12 = ["אי", "נימא", "דאקניה", "ניהליה", "לאלתר", "פשיטא", "דמותר", "דעד", "כאן", "לא", "בא", "עליה"]) ∧
    (t ≤ o → o < i → owns2173 t o ∧ ¬ payment2173 o i) := by
  refine ⟨by decide, ?_⟩
  unfold owns2173 payment2173
  omega

end Talmud.SacrificedBeforeIntercourse
