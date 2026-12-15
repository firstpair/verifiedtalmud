import VerifiedTalmud.Catalog
/-! 52b:2–3. The first flag marks a torn rib, the second a torn vertebra. One ruling speaks of a rib without its vertebra, the other of a vertebra without a rib. The first flag marks a vertebra torn without a rib, the second the lower end of the spine where no rib is attached. Only there is such a case found. -/
namespace Talmud.VertebraWithoutRibAtTheEnd
open Catalog

def paragraph2 : List String := ["הכא", "צלע", "בלא", "חוליא", "התם", "חוליא", "בלא", "צלע"]
def paragraph3 : List String := ["בשלמא", "צלע", "בלא", "חוליא", "משכחת", "לה", "אלא", "חוליא", "בלא", "צלע", "היכי", "משכחת", "לה", "בשילהי", "כפלי"]

def words : List String := paragraph2 ++ paragraph3
abbrev tereifa (ribTorn vertebraTorn : Bool) : Bool := ribTorn && !vertebraTorn
abbrev possibleCase (vertebraWithoutRib atLowerEnd : Bool) : Bool := !vertebraWithoutRib || atLowerEnd

theorem textualCase (r : Bool) :
    ((words.drop 0).take 8 = ["הכא", "צלע", "בלא", "חוליא", "התם", "חוליא", "בלא", "צלע"]) ∧
    (tereifa r false = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (e : Bool) :
    ((words.drop 21).take 2 = ["בשילהי", "כפלי"]) ∧
    (possibleCase true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.VertebraWithoutRibAtTheEnd
