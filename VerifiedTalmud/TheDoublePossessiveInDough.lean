import VerifiedTalmud.Catalog
/-! 38a:7. The final four tokens show the repeated possessive and the explicit count. Allow either a general ownership issue or a local repeated possessive to generate the dispute. With repetition confined to dough, extension to the other cases requires the general issue. -/
namespace Talmud.TheDoublePossessiveInDough
open Catalog

def words : List String := ["הכי", "קאמר", "(ליה)", "לימא", "מדפליגי", "בעיסה", "בהנך", "נמי", "פליגי", "או", "דילמא", "שאני", "התם", "דכתיב", "עריסותיכם", "עריסותיכם", "תרי", "זימני"]

abbrev extend197 (general repeated : Bool) := general || repeated

theorem textualCase  :
    ((words.drop 14).take 4 = ["עריסותיכם", "עריסותיכם", "תרי", "זימני"]) ∧
    (words.drop 14 = ["עריסותיכם","עריסותיכם","תרי","זימני"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    ((words.drop 3).take 6 = ["לימא", "מדפליגי", "בעיסה", "בהנך", "נמי", "פליגי"] ∧
     (words.drop 9).take 4 = ["או", "דילמא", "שאני", "התם"]) ∧
    (extend197 g true = true ∧ (extend197 g false = true ↔ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TheDoublePossessiveInDough
