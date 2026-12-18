import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LampInference
open Catalog
set_option autoImplicit false

def evidence (p : Person) (d n : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (d ∧ n)

def attribution15 : List String := ["אלא", "אמר", "רב", "ששת", "בריה", "דרב", "אידי", "רבי", "יהודה", "דנרות", "היא", "דתניא", "מטלטלין", "נר", "חדש", "אבל", "לא", "ישן", "דברי", "רבי", "יהודה"]

def participant (p : Person) : Bool :=
  if p = «rav-sheshet-b-rav-idi» then decide ((attribution15.drop 2).take 5 = ["רב", "ששת", "בריה", "דרב", "אידי"]) else
  false

theorem gap (d n : Prop) : (participant «rav-sheshet-b-rav-idi» = true) ∧
    ((d ∧ ¬ evidence «rabbi-yehudah-b-ilai» d n) ↔ d ∧ ¬n) := by
  refine ⟨by decide, ?_⟩
  unfold evidence at *
  grind

theorem independent (d : Prop) : (participant «rav-sheshet-b-rav-idi» = true) ∧
    ((evidence «rabbi-yehudah-b-ilai» d True ∧ ¬ evidence «rabbi-yehudah-b-ilai» d False) ↔ d) := by
  refine ⟨by decide, ?_⟩
  unfold evidence at *
  grind

end Talmud.LampInference
