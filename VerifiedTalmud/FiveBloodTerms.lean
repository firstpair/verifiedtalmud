import VerifiedTalmud.Catalog
/-! 4b:28. TEXT Check the five repeated introductions and the five distinguishable endings in Rava’s enumeration. -/
namespace Talmud.FiveBloodTerms
open Catalog

def words : List String := ["ואמר", "רבא", "חמשה", "לאוין", "האמורין", "בדם", "למה", "אחת", "לדם", "חולין", "ואחת", "לדם", "קדשים", "ואחת", "לדם", "כיסוי", "ואחת", "לדם", "איברין", "ואחת", "לדם", "התמצית"]

def entries (p : Person) := if p = «rava» then [9,12,15,18,21] else ([] : List Nat)

theorem heads : ((entries «rava»).map fun i => words[i-1]?) = List.replicate 5 (some "לדם") := by decide

theorem labels : ((entries «rava»).map fun i => words[i]!).Nodup ∧
    ((entries «rava»).map fun i => words[i]!) = ["חולין","קדשים","כיסוי","איברין","התמצית"] := by decide

end Talmud.FiveBloodTerms
