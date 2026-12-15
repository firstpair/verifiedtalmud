import VerifiedTalmud.Catalog
/-! 60a:3. The first flag marks that the gentile pours from the barrel, the second that the gentile tilts the beaker. Rav Pappa forbids the wine when the gentile pours, since it comes by his force. The flags are as above. Then the wine is permitted, unless the gentile tilts the beaker. -/
namespace Talmud.WhoPoursTheWine
open Catalog

def words : List String := ["אמר", "רב", "פפא", "עובד", "כוכבים", "אדנא", "וישראל", "אכובא", "חמרא", "אסיר", "מ\"ט", "כי", "קאתי", "מכח", "עובד", "כוכבים", "קאתי", "ישראל", "אדנא", "ועובד", "כוכבים", "אכובא", "חמרא", "שרי", "ואי", "מצדד", "צדודי", "אסיר"]

abbrev wineForbidden (gentilePours gentileTilts : Bool) : Bool := gentilePours || gentileTilts

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 7 = ["עובד", "כוכבים", "אדנא", "וישראל", "אכובא", "חמרא", "אסיר"]) ∧
    (wineForbidden true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 17).take 11 = ["ישראל", "אדנא", "ועובד", "כוכבים", "אכובא", "חמרא", "שרי", "ואי", "מצדד", "צדודי", "אסיר"]) ∧
    (wineForbidden false t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WhoPoursTheWine
