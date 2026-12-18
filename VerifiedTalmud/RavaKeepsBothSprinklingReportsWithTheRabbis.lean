import VerifiedTalmud.Catalog
import VerifiedTalmud.UnaimedSprinklingOfTheHeifer
/-! 27b:19. With opposite verdicts for imprecise sprinkling, refine the test from 27b:4 by requiring the same circumstances. Rava keeps the same authority. In 28a:1 the priest faces the entrance in one case and faces north or south in the other. Hold orientation fixed. Opposite rulings then require a difference in authority, the approach taken by Rav Ḥisda earlier in the discussion. -/
namespace Talmud.RavaKeepsBothSprinklingReportsWithTheRabbis
open Catalog

def words : List String := ["רבא", "אמר", "הא", "והא", "רבנן"]

abbrev conflict1394 := Talmud.UnaimedSprinklingOfTheHeifer.baraitotConflict
abbrev clash1394 (sameTeacher facingA facingB : Bool) := conflict1394 sameTeacher false && (facingA == facingB)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["רבא", "אמר", "הא", "והא", "רבנן"]) ∧
    (clash1394 true a b = false ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (s f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 3 = ["הא", "והא", "רבנן"]) ∧
    (clash1394 s f f = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.RavaKeepsBothSprinklingReportsWithTheRabbis
