import VerifiedTalmud.Catalog
/-! 97a:21–22. Count the aunt prohibition once and hold the separate restriction on an outstanding levirate bond fixed. Assume no other brothers survive the father. His death removes the outstanding bond in this example. -/
namespace Talmud.OverlappingProhibitionsForTheWidow
open Catalog

def paragraph21 : List String := ["ותיפוק", "ליה", "משום", "דודתו", "לעבור", "עליה", "בשני", "לאוין"]
def paragraph22 : List String := ["ותיפוק", "ליה", "משום", "יבמה", "לשוק", "לעבור", "עליה", "בשלשה", "לאוין", "ואיבעית", "אימא", "לאחר", "מיתה"]

def words : List String := paragraph21 ++ paragraph22
abbrev count (specific bond : Bool) : Nat := 1 + specific.toNat + bond.toNat

theorem textualCase (b : Bool) :
    ((words.drop 0).take 8 = ["ותיפוק", "ליה", "משום", "דודתו", "לעבור", "עליה", "בשני", "לאוין"]) ∧
    (count true b = count false b + 1) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 13).take 4 = ["לעבור", "עליה", "בשלשה", "לאוין"] ∧
     (words.drop 17).take 4 = ["ואיבעית", "אימא", "לאחר", "מיתה"]) ∧
    (count true b = (if b then 3 else 2)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OverlappingProhibitionsForTheWidow
