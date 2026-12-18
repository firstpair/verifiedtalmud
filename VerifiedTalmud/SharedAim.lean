import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SharedAim
open Catalog

/- SOURCE: Sotah 8b:3.
MODELING: Model the reported agreement with Nahman's principle and disagreement over which burden weighs more, using abstract strict preference scores. No actual ruling is evaluated. -/

def preferA (shame : Nat) (pain : Nat) := shame<pain

def preferB (shame : Nat) (pain : Nat) := pain<shame

def attribution3 : List String := ["לימא", "דרב", "נחמן", "תנאי", "היא", "לא", "דכולי", "עלמא", "אית", "להו", "דרב", "נחמן", "והכא", "בהא", "קמיפלגי", "מר", "סבר", "בזיוניה", "עדיף", "ליה", "טפי", "מצערא", "דגופיה", "ומר", "סבר", "צערא", "דגופיה", "עדיף", "ליה", "טפי", "מבזיוניה"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution3.drop 8).take 4 = ["אית", "להו", "דרב", "נחמן"]) else
  false

theorem undecidedTie (shame : Nat) (pain : Nat) : (participant «rav-nachman-b-yaakov» = true) ∧
    (¬preferA shame pain ∧ ¬preferB shame pain ↔ shame=pain) := by
  refine ⟨by decide, ?_⟩
  unfold preferA preferB at *
  grind

theorem switchingJudgments (shame : Nat) (pain : Nat) : (participant «rav-nachman-b-yaakov» = true) ∧
    (preferA shame pain → ∀ n : Nat, preferB (shame+n) pain ↔ pain-shame<n) := by
  refine ⟨by decide, ?_⟩
  unfold preferA preferB at *
  grind

end Talmud.SharedAim
