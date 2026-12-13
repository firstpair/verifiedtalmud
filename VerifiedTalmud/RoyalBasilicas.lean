import VerifiedTalmud.Catalog
/-! 16b:13–14. Compare the two versions of Rava on the three ordinary buildings listed here. Exclude judicial installations. -/
namespace Talmud.RoyalBasilicas
open Catalog

inductive Use where | royal | bath | storage deriving DecidableEq
def permit (p : Person) (second : Bool) (u : Use) := p = «rava» && (second || u != .royal)
theorem disputed (u : Use) :
    permit «rava» false u ≠ permit «rava» true u ↔ u = .royal := by cases u <;> decide
def uses (p : Person) : List Use := if p = «rabbi-yochanan-b-napacha» then [.royal,.bath,.storage] else []
theorem tallies :
    ((uses «rabbi-yochanan-b-napacha»).filter (permit «rava» false)).length = 2 ∧
    ((uses «rabbi-yochanan-b-napacha»).filter (permit «rava» true)).length = 3 := by decide

end Talmud.RoyalBasilicas
