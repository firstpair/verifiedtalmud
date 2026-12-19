import VerifiedTalmud.Catalog
/-! 31b:5–6. Derived. From that only. -/
namespace Talmud.DerivedFromTestimony
open Catalog

def paragraph5 : List String := ["מושבע", "מפי", "אחרים", "בפקדון", "מנא", "להו", "לרבנן", "דחייב", "לאו", "דגמרי", "לה", "מעדות", "ושמע", "מינה", "בדון", "מינה", "ומינה", "פליגי"]
def paragraph6 : List String := ["מההיא", "אין", "מהא", "ליכא", "למשמע", "מינה:"]

def words : List String := paragraph5 ++ paragraph6
abbrev derived4371 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 4 = ["לאו", "דגמרי", "לה", "מעדות"]) ∧
    (derived4371 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 6 = ["מההיא", "אין", "מהא", "ליכא", "למשמע", "מינה:"]) ∧
    (derived4371 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DerivedFromTestimony
