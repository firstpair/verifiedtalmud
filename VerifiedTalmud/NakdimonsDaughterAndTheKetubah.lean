import VerifiedTalmud.Catalog
/-! 66b:12–13. The two estates were combined; the first flag marks that, and the loss of her father’s wealth carried the other with it. A thousand thousands of gold dinars, besides her father-in-law’s gift. -/
namespace Talmud.NakdimonsDaughterAndTheKetubah
open Catalog

def paragraph12 : List String := ["אמרה", "לו", "רבי", "פרנסני", "אמר", "לה", "בתי", "מי", "את", "אמרה", "לו", "בת", "נקדימון", "בן", "גוריון", "אני", "אמר", "לה", "בתי", "ממון", "של", "בית", "אביך", "היכן", "הלך", "אמרה", "לו", "רבי", "לא", "כדין", "מתלין", "מתלא", "בירושלים", "מלח", "ממון", "חסר", "ואמרי", "לה", "חסד", "ושל", "בית", "חמיך", "היכן", "הוא", "אמרה", "לו", "בא", "זה", "ואיבד", "את", "זה"]
def paragraph13 : List String := ["אמרה", "לו", "רבי", "זכור", "אתה", "כשחתמת", "על", "כתובתי", "אמר", "להן", "לתלמידיו", "זכור", "אני", "כשחתמתי", "על", "כתובתה", "של", "זו", "והייתי", "קורא", "בה", "אלף", "אלפים", "דינרי", "זהב", "מבית", "אביה", "חוץ", "משל", "חמיה", "בכה", "רבן", "יוחנן", "בן", "זכאי", "ואמר", "אשריכם", "ישראל", "בזמן", "שעושין", "רצונו", "של", "מקום", "אין", "כל", "אומה", "ולשון", "שולטת", "בהם", "ובזמן", "שאין", "עושין", "רצונו", "של", "מקום", "מוסרן", "ביד", "אומה", "שפלה", "ולא", "ביד", "אומה", "שפלה", "אלא", "ביד", "בהמתן", "של", "אומה", "שפלה"]

def words : List String := paragraph12 ++ paragraph13
abbrev lostTogether (combined fathersLost : Bool) := combined && fathersLost

def inPassage (p : Person) : Bool :=
  if p = «nakdimon» then decide ((words.drop 11).take 4 = ["בת", "נקדימון", "בן", "גוריון"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 81).take 5 = ["בכה", "רבן", "יוחנן", "בן", "זכאי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «nakdimon» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 46).take 5 = ["בא", "זה", "ואיבד", "את", "זה"]) ∧
    (lostTogether true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (thousand : Nat) :
    (inPassage «nakdimon» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 72).take 4 = ["אלף", "אלפים", "דינרי", "זהב"]) ∧
    (thousand = 1000 → thousand * 1000 = 1000000) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NakdimonsDaughterAndTheKetubah
