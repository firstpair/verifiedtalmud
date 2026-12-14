import VerifiedTalmud.Catalog
/-! 100a:5. The flag records that the public has taken hold of the strip as a path. The rule speaks only of a path established by the public. -/
namespace Talmud.PublicBoundaryPath
open Catalog

def words : List String := ["וטעמא", "מאי", "משום", "דרב", "יהודה", "דאמר", "רב", "יהודה", "מצר", "שהחזיקו", "בו", "רבים", "אסור", "לקלקלו"]

abbrev mayRuin (publicHeld : Bool) := !publicHeld

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 2 = ["דרב", "יהודה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 8).take 6 = ["מצר", "שהחזיקו", "בו", "רבים", "אסור", "לקלקלו"]) ∧
    (mayRuin p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 12).take 2 = ["אסור", "לקלקלו"]) ∧
    (mayRuin false = true ∧ (mayRuin a = mayRuin b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PublicBoundaryPath
