import VerifiedTalmud.Catalog
/-! 8b:9–11. The first flag says the leprosy was confirmed, the second that he has been released. Rav Shmuel bar Yitzḥak, teaching before Rav Huna, reads it as pure from the outset from loosening hair and rending garments. There it means pure from now on: if he sees again he does not render vessels impure retroactively. -/
namespace Talmud.PureFromTheOutset
open Catalog

def paragraph9 : List String := ["מנהני", "מילי", "דתני", "רב", "שמואל", "בר", "יצחק", "קמיה", "דרב", "הונא", "(ויקרא", "יג,", "ו)", "וטהרו", "הכהן", "מספחת", "היא", "וכבס", "בגדיו", "וטהר", "טהור", "מפריעה", "ופרימה", "דמעיקרא"]
def paragraph10 : List String := ["א\"ל", "רבא", "אלא", "מעתה", "גבי", "זב", "דכתיב", "(ויקרא", "טו,", "יג)", "וכבס", "בגדיו", "וטהר", "התם", "מאי", "וטהר", "מעיקרא", "איכא"]
def paragraph11 : List String := ["אלא", "טהור", "השתא", "מלטמא", "כלי", "חרס", "בהיסט", "אע\"ג", "דהדר", "חזי", "לא", "מטמא", "למפרע"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev mustLoosenAndRend (confirmed released : Bool) : Bool := confirmed && !released
abbrev defilesRetroactively (afterPurification seesAgain : Bool) : Bool := seesAgain && !afterPurification

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 3).take 4 = ["רב", "שמואל", "בר", "יצחק"]) else
  if p = «rav-huna» then decide ((words.drop 7).take 3 = ["קמיה", "דרב", "הונא"]) else
  if p = «rava» then decide ((words.drop 25).take 3 = ["רבא", "אלא", "מעתה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 4 = ["טהור", "מפריעה", "ופרימה", "דמעיקרא"]) ∧
    (mustLoosenAndRend false false = false ∧ mustLoosenAndRend true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rava» = true ∧
     (words.drop 43).take 12 = ["טהור", "השתא", "מלטמא", "כלי", "חרס", "בהיסט", "אע\"ג", "דהדר", "חזי", "לא", "מטמא", "למפרע"]) ∧
    (defilesRetroactively true true = false ∧ defilesRetroactively false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PureFromTheOutset
