import VerifiedTalmud.Catalog
/-! 61b:15. The first flag marks that a gentile was found standing among the barrels, the second that he would be seized as a thief for touching them. Rava permits the wine when he would be seized as a thief. A gentile found among the barrels is the case discussed; if none was found the wine is permitted whatever the deterrent, and if one was found without the deterrent it is forbidden. -/
namespace Talmud.GentileAmongTheBarrelsOfTheCity
open Catalog

def words : List String := ["ההוא", "כרכא", "דהוה", "יתיב", "ביה", "חמרא", "דישראל", "אשתכח", "עובד", "כוכבים", "דהוה", "קאי", "ביני", "דני", "אמר", "רבא", "אם", "נתפס", "עליו", "כגנב", "חמרא", "שרי", "ואי", "לא", "אסור:"]

abbrev wineOk (gentileFound catchableAsThief : Bool) : Bool := !gentileFound || catchableAsThief

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 15).take 1 = ["רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 6 = ["אם", "נתפס", "עליו", "כגנב", "חמרא", "שרי"]) ∧
    (wineOk true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (g : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 7 = ["אשתכח", "עובד", "כוכבים", "דהוה", "קאי", "ביני", "דני"]) ∧
    (wineOk g false = false ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.GentileAmongTheBarrelsOfTheCity
