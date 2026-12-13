import VerifiedTalmud.Catalog
/-! 45b:2-3. Ravina’s answer to the two proposed tests. Compare just the two specified possible objections to propriety. -/
namespace Talmud.DignityOfBetrothal
open Catalog

def objection (p : Person) (greens market : Bool) :=
  p = «ravina-(i)» && (greens || market)


theorem replaceGift (m : Bool) :
    objection «ravina-(i)» true m ≠ objection «ravina-(i)» false m ↔ m = false := by cases m <;> decide

theorem move (g : Bool) :
    objection «ravina-(i)» g true ≠ objection «ravina-(i)» g false ↔ g = false := by cases g <;> decide

end Talmud.DignityOfBetrothal
