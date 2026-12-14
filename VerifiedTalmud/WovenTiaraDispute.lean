import VerifiedTalmud.Catalog
/-! 59b:4–5. The flag marks a cast tiara as opposed to a woven one. The dispute is limited to the woven kind. -/
namespace Talmud.WovenTiaraDispute
open Catalog

def paragraph4 : List String := ["כלילא", "רב", "אסר", "ושמואל", "שרי"]
def paragraph5 : List String := ["דאניסכא", "כולי", "עלמא", "לא", "פליגי", "דאסור", "כי", "פליגי", "דארוקתא", "מר", "סבר", "אניסכא", "עיקר", "ומר", "סבר", "ארוקתא", "עיקר"]

def words : List String := paragraph4 ++ paragraph5
abbrev ravForbids (_cast : Bool) := true
abbrev shmuelForbids (cast : Bool) := cast

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["רב", "אסר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["ושמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 6 = ["דאניסכא", "כולי", "עלמא", "לא", "פליגי", "דאסור"]) ∧
    (ravForbids true = shmuelForbids true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 3 = ["כי", "פליגי", "דארוקתא"]) ∧
    (ravForbids c ≠ shmuelForbids c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WovenTiaraDispute
