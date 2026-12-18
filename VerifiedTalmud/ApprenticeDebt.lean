import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ApprenticeDebt
open Catalog
set_option autoImplicit false

def loan (p : Person) (c k l d : Nat) := p=«rav» ∧ (c<k ∧ c+l=k ∧ d<l)

def attribution18 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "מאי", "דכתיב", "(מיכה", "ב,", "ב)", "ועשקו", "גבר", "וביתו", "ואיש", "ונחלתו", "מעשה", "באדם", "אחד", "שנתן", "עיניו", "באשת", "רבו", "ושוליא", "דנגרי", "הוה"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution18.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «micah» then decide ((attribution18.drop 7).take 1 = ["(מיכה"]) else
  false

theorem position (c k l d : Nat) (h : loan «rav» c k l d) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «micah» = true) ∧
    (l=k-c ∧ c+d<k) := by
  refine ⟨by decide, ?_⟩
  unfold loan at *
  grind

theorem residual (c k l d x : Nat) (h : loan «rav» c k l d) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «micah» = true) ∧
    ((l≤d+x ↔ k≤c+d+x) ∧ 0<l-d) := by
  refine ⟨by decide, ?_⟩
  unfold loan at *
  grind

end Talmud.ApprenticeDebt
