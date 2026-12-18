import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AdditionalProhibition
open Catalog

/- SOURCE: Makkot 22a:3.
MODELING: Aha son of Rava challenges the proposed wood by identifying an additional prohibition. Treat the counted entry as already present and keep the other entries fixed. -/

def objection (p : Person) (count : Nat) (total : Nat) := p=«rav-aha-b-rava» ∧ total=count+1

def replacement (count : Nat) (total : Nat) := total=count

def attribution3 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "ולילקי", "נמי", "משום", "(דברים", "ז,", "כו)", "לא", "תביא", "תועבה", "אל", "ביתך", "אלא", "הכא", "במאי", "עסקינן", "כגון", "שבישלו", "בעצי", "הקדש", "ואזהרתיה", "מהכא", "(דברים", "יב,", "ג)", "ואשריהם", "תשרפון", "באש", "(דברים", "יב,", "ד)", "לא", "תעשון", "כן", "לה'", "אלהיכם:"]

def participant (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((attribution3.drop 5).take 2 = ["לרב", "אשי"]) else
  false

theorem fixedList (count : Nat) (total : Nat) : (participant «rav-ashi» = true) ∧
    (objection «rav-aha-b-rava» count total → ¬replacement count total ∧ count<total) := by
  refine ⟨by decide, ?_⟩
  unfold objection replacement at *
  grind

theorem offsettingAdjustment (rest : Nat) (count : Nat) : (participant «rav-ashi» = true) ∧
    (objection «rav-aha-b-rava» rest count ↔ 0<count ∧ rest=count-1) := by
  refine ⟨by decide, ?_⟩
  unfold objection at *
  grind

end Talmud.AdditionalProhibition
