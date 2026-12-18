import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FirstExpressionTiming
open Catalog

/- SOURCE: Zevachim 30a:14–15.
MODELING: Use only Yehuda's explicit time-first condition as Rav Dimi's cited precedent for Meir's first-expression principle. No conclusion about simultaneous intent. -/

def timeFirst (p : Person) (time : Nat) (place : Nat) := p=«rabbi-yehudah-b-ilai» ∧ time<place

def attribution14 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "רבי", "מאיר", "בשיטת", "רבי", "יהודה", "אמרה", "דאמר", "תפוס", "לשון", "ראשון"]

def participant (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((attribution14.drop 2).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-meir» then decide ((attribution14.drop 5).take 2 = ["רבי", "מאיר"]) else
  false

theorem commonshift (time : Nat) (place : Nat) : (participant «rav-dimi» = true ∧
     participant «rabbi-meir» = true) ∧
    (∀ n : Nat, timeFirst «rabbi-yehudah-b-ilai» (time+n) (place+n) ↔ timeFirst «rabbi-yehudah-b-ilai» time place) := by
  refine ⟨by decide, ?_⟩
  unfold timeFirst at *
  grind

theorem lossOfPrecedence (time : Nat) (place : Nat) : (participant «rav-dimi» = true ∧
     participant «rabbi-meir» = true) ∧
    (timeFirst «rabbi-yehudah-b-ilai» time place → ∀ n : Nat, ¬timeFirst «rabbi-yehudah-b-ilai» (time+n) place ↔ place-time≤n) := by
  refine ⟨by decide, ?_⟩
  unfold timeFirst at *
  grind

end Talmud.FirstExpressionTiming
