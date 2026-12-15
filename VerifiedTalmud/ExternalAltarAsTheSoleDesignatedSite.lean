import VerifiedTalmud.Catalog
/-! 12b:5. Limit the domain to the two altars and the purpose of consecration in this baraita. Compare the exclusive designation with one allowing either site. Leave actual performance and validity outside the model. -/
namespace Talmud.ExternalAltarAsTheSoleDesignatedSite
open Catalog

def words : List String := ["(תנא", "לא", "הוקדש", "אלא", "לכפר", "על", "מזבח", "החיצון):"]

inductive Site where | inner | outer deriving DecidableEq
abbrev designated (s : Site) := s = .outer
abbrev proposed (both : Bool) (s : Site) := both = true ∨ designated s

theorem textualCase (a b : Site) :
    ((words.drop 1).take 7 = ["לא", "הוקדש", "אלא", "לכפר", "על", "מזבח", "החיצון):"]) ∧
    (designated a → designated b → a = b) := by
  refine ⟨by decide, ?_⟩
  intro ha hb; exact ha.trans hb.symm

theorem consequence (s : Site) :
    ((words.drop 1).take 7 = ["לא", "הוקדש", "אלא", "לכפר", "על", "מזבח", "החיצון):"]) ∧
    ((proposed true s ∧ ¬ proposed false s) ↔ s = .inner) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ExternalAltarAsTheSoleDesignatedSite
