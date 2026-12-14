import VerifiedTalmud.Catalog
/-! 39a:10–11. The first flag marks scales shed by the fish and the second that they were visible against the white vessel. The first flag marks the suspicious name batei and the second that something unclean was later found in it. -/
namespace Talmud.FishOfWhiteVesselAndBatei
open Catalog

def paragraph10 : List String := ["רב", "אשי", "איקלע", "לההוא", "אתרא", "אייתו", "לקמיה", "נונא", "דהוי", "דמי", "לשפרנונא", "חפייה", "במשיכלי", "חיורי", "חזא", "ביה", "קלפי", "ושרייה", "רבה", "בר", "בר", "חנה", "איקלע", "לאקרא", "דאגמא", "קריבו", "ליה", "צחנתא", "שמעיה", "לההוא", "גברא", "דהוה", "קרי", "ליה", "באטי"]
def paragraph11 : List String := ["אמר", "מדקא", "קרי", "ליה", "באטי", "ש\"מ", "דבר", "טמא", "אית", "ביה", "לא", "אכל", "מיניה", "לצפרא", "עיין", "בה", "אשכח", "ביה", "דבר", "טמא", "קרי", "אנפשיה", "(משלי", "יב,", "כא)", "לא", "יאונה", "לצדיק", "כל", "און:"]

def words : List String := paragraph10 ++ paragraph11
abbrev permitted (shedsScales seenInWhite : Bool) := shedsScales && seenInWhite
abbrev abstains (suspectName foundUnclean : Bool) := suspectName || foundUnclean

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "איקלע"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 18).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (s w : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 14).take 4 = ["חזא", "ביה", "קלפי", "ושרייה"]) ∧
    (permitted s w = true ↔ (s = true ∧ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem consequence (s f : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 36).take 9 = ["מדקא", "קרי", "ליה", "באטי", "ש\"מ", "דבר", "טמא", "אית", "ביה"]) ∧
    (abstains true f = true ∧ (abstains s f = false ↔ (s = false ∧ f = false))) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.FishOfWhiteVesselAndBatei
