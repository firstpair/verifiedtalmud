import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 76a:17–19. The flags mark an explicit verse and a daughter born from a rape. No explicit verse covers that daughter, so the punishment is derived from the priest’s daughter. The flags mark that the man is the woman’s father and that she profanes her father. In adultery a priest’s daughter profanes her father and her paramour is not burned; here the father profanes her, so he is burned. -/
namespace Talmud.DaughterOfARapedWomanBurned
open Catalog

def paragraph17 : List String := ["תני", "אבוה", "דרבי", "אבין", "לפי", "שלא", "למדנו", "לבתו", "מאנוסתו", "הוצרך", "הכתוב", "לומר", "(ויקרא", "כא,", "ט)", "ובת", "איש", "כהן"]
def paragraph18 : List String := ["אי", "מה", "בת", "כהן", "היא", "בשרפה", "ואין", "בועלה", "בשרפה", "אף", "בתו", "מאנוסתו", "היא", "בשרפה", "ואין", "בועלה", "בשרפה"]
def paragraph19 : List String := ["אמר", "אביי", "אמר", "קרא", "(ויקרא", "כא,", "ט)", "את", "אביה", "היא", "מחללת", "מי", "שמחללת", "את", "אביה", "יצתה", "זו", "שאביה", "מחללה"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev needsVerse (explicit fromRape : Bool) : Bool := fromRape && !explicit
abbrev manBurned (manIsFather sheProfanesFather : Bool) : Bool := manIsFather && !sheProfanesFather

def inPassage (p : Person) : Bool :=
  if p = «father-of-rabbi-avin» then decide ((words.drop 0).take 4 = ["תני", "אבוה", "דרבי", "אבין"]) else
  if p = «abaye» then decide ((words.drop 35).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «father-of-rabbi-avin» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 5 = ["לפי", "שלא", "למדנו", "לבתו", "מאנוסתו"]) ∧
    (needsVerse e true = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (m : Bool) :
    (inPassage «father-of-rabbi-avin» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 46).take 8 = ["מי", "שמחללת", "את", "אביה", "יצתה", "זו", "שאביה", "מחללה"]) ∧
    (manBurned true false = true ∧ manBurned m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.DaughterOfARapedWomanBurned
