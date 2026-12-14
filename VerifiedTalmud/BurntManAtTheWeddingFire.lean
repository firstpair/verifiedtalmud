import VerifiedTalmud.Catalog
/-! 115a:5–6. The first flag marks that she pointed to her husband, the second that a body was found; here both hold, unlike the smoke-filled house. The first flag marks the burnt man, the second that he may have been another who came to rescue. -/
namespace Talmud.BurntManAtTheWeddingFire
open Catalog

def paragraph5 : List String := ["סבר", "רב", "חייא", "בר", "אבין", "למימר", "היינו", "עישינו", "עלינו", "בית", "עישינו", "עלינו", "מערה", "אמר", "רבא", "מי", "דמי", "התם", "לא", "קאמרה", "חזו", "גבראי", "חזו", "גבראי", "ועוד", "גברא", "חרוכא", "דשדי", "ופסתא", "דידא", "דשדיא"]
def paragraph6 : List String := ["ורב", "חייא", "בר", "אבין", "גברא", "חרוכא", "דשדיא", "אימא", "איניש", "אחרינא", "אתא", "לאצולי", "ואכילתיה", "נורא", "ופסתא", "דידא", "דשדיא", "נורא", "איתליא", "ואתיליד", "ביה", "מומא", "ומחמת", "כיסופא", "אזל", "וערק", "לעלמא"]

def words : List String := paragraph5 ++ paragraph6
abbrev believedNow (pointedToHusband bodyFound : Bool) := pointedToHusband && bodyFound
abbrev doubtRemains (burntMan anotherRescuer : Bool) := burntMan && anotherRescuer

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 0).take 5 = ["סבר", "רב", "חייא", "בר", "אבין"]) else
  if p = «rava» then decide ((words.drop 13).take 4 = ["אמר", "רבא", "מי", "דמי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 5 = ["התם", "לא", "קאמרה", "חזו", "גבראי"]) ∧
    (believedNow true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rava» = true ∧
     (words.drop 38).take 5 = ["אימא", "איניש", "אחרינא", "אתא", "לאצולי"]) ∧
    (doubtRemains true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BurntManAtTheWeddingFire
