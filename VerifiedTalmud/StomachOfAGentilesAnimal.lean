import VerifiedTalmud.Catalog
/-! 116a:17. The flag says whether the curdling used the skin of a kosher stomach. Permitted. -/
namespace Talmud.StomachOfAGentilesAnimal
open Catalog

def words : List String := ["מתני׳", "קבת", "עובד", "כוכבים", "ושל", "נבלה", "הרי", "זו", "אסורה", "המעמיד", "בעור", "של", "קבה", "כשרה"]

abbrev permitted2508 (kosherSkin : Bool) : Bool := kosherSkin

theorem textualCase  :
    ((words.drop 1).take 8 = ["קבת", "עובד", "כוכבים", "ושל", "נבלה", "הרי", "זו", "אסורה"]) ∧
    (permitted2508 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["המעמיד", "בעור", "של", "קבה", "כשרה"]) ∧
    (permitted2508 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StomachOfAGentilesAnimal
