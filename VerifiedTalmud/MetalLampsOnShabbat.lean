import VerifiedTalmud.Catalog
/-! 15a:1–2. All metal lamps may be moved except one kindled on that Shabbat. The flags mark a metal lamp and a lamp kindled on that Shabbat. The lamp was set aside by the owner’s own action when he lit it; an animal is not set aside by his hands. -/
namespace Talmud.MetalLampsOnShabbat
open Catalog

def paragraph1 : List String := ["כל", "נרות", "של", "מתכת", "מטלטלין", "חוץ", "מן", "הנר", "שהדליקו", "בו", "באותה", "שבת"]
def paragraph2 : List String := ["ודלמא", "שאני", "התם", "דהוא", "דחי", "ליה", "בידים"]

def words : List String := paragraph1 ++ paragraph2
abbrev movable (metal kindledThatShabbat : Bool) : Bool := metal && !kindledThatShabbat
abbrev setAside (kindled byOwnHand : Bool) : Bool := kindled && byOwnHand

theorem textualCase (m : Bool) :
    ((words.drop 0).take 5 = ["כל", "נרות", "של", "מתכת", "מטלטלין"]) ∧
    (movable true false = true ∧ movable m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (h : Bool) :
    ((words.drop 15).take 4 = ["דהוא", "דחי", "ליה", "בידים"]) ∧
    (setAside true false = false ∧ setAside true true = true ∧ setAside false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.MetalLampsOnShabbat
