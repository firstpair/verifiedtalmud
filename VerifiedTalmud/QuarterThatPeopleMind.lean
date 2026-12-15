import VerifiedTalmud.Catalog
/-! 100b:27–28. When he said to cut the trees without specifying when, people do not mind olives worth less than a quarter (log of oil), so the buyer keeps such a yield. Rabbi Shimon ben Pazi goes on to define the quarter of which they spoke; a yield of exactly that amount is one people mind. -/
namespace Talmud.QuarterThatPeopleMind
open Catalog

def paragraph27 : List String := ["לא", "צריכא", "דאמר", "ליה", "סתמא", "פחות", "מרביעית", "לא", "קפדי", "אינשי", "רביעית", "קפדי", "אינשי"]
def paragraph28 : List String := ["א\"ר", "שמעון", "בן", "פזי", "ורביעית", "שאמרו"]

def words : List String := paragraph27 ++ paragraph28
abbrev minds (value quarter : Nat) : Bool := decide (quarter ≤ value)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-pazzi» then decide ((words.drop 14).take 3 = ["שמעון", "בן", "פזי"]) else
  false

theorem textualCase (v q : Nat) :
    (inPassage «rabbi-shimon-b-pazzi» = true ∧
     (words.drop 5).take 5 = ["פחות", "מרביעית", "לא", "קפדי", "אינשי"]) ∧
    (v < q → minds v q = false) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [minds]
  omega

theorem consequence (q : Nat) :
    (inPassage «rabbi-shimon-b-pazzi» = true ∧
     (words.drop 17).take 2 = ["ורביעית", "שאמרו"]) ∧
    (minds q q = true) := by
  refine ⟨by decide, ?_⟩
  simp [minds]

end Talmud.QuarterThatPeopleMind
