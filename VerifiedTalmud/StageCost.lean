import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.StageCost
open Catalog
set_option autoImplicit false

def status (p : Person) (g s t : Nat) (r : Prop) := g≤s ∧ (p=«rabbi-yehudah-b-ilai» ∧ (r ↔ t≤g) ∨ p=«shimon-bar-yochai» ∧ (r ↔ t≤s))

def attribution15 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "שלשתן", "מקרא", "אחד", "דרשו", "(ויקרא", "יד,", "לב)", "אשר", "לא", "תשיג", "ידו", "בטהרתו", "ר\"ש", "סבר", "דבר", "המכפרו", "ר'", "יהודה", "סבר", "דבר", "המכשירו", "ר'", "אליעזר", "בן", "יעקב", "אומר", "דבר", "הגורם", "לו", "טהרה", "ומאי", "נינהו", "ציפרין:"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution15.drop 0).take 5 = ["אמר", "רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((attribution15.drop 3).take 3 = ["אמר", "רב", "שלשתן"]) else
  false

theorem separate (g s t : Nat) (r : Prop) (x : status «rabbi-yehudah-b-ilai» g s t r) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true) ∧
    ((¬status «shimon-bar-yochai» g s t r ↔ g<t ∧ t≤s)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold status at *
  grind

theorem asymmetry (g s t : Nat) (a b : Prop) (x : status «rabbi-yehudah-b-ilai» g s t a) (y : status «shimon-bar-yochai» g s t b) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true) ∧
    ((a → b) ∧ (¬b → s<t)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold status at *
  grind

end Talmud.StageCost
