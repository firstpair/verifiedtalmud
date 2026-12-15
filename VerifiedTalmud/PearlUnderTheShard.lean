import VerifiedTalmud.Catalog
/-! 17b:2–4. The first flag says she produced a get, the second her ketubba. The mishna lets her collect with the get alone, which Rabbi Yoḥanan calls a pearl found under a shard. The first flag says the place writes marriage contracts, the second that she holds hers. Perhaps the mishna is about places that do not write them, where the get is her ketubba; where they write them she would need the document (Abaye later retracts). -/
namespace Talmud.PearlUnderTheShard
open Catalog

def paragraph2 : List String := ["א\"ל", "רבי", "חייא", "בר", "אבא", "לרבי", "יוחנן", "ולא", "משנתינו", "היא", "זו", "(כתובות", "פח", "ב)", "הוציאה", "גט", "ואין", "עמו", "כתובה", "גובה", "כתובתה"]
def paragraph3 : List String := ["א\"ל", "אי", "לאו", "דדלאי", "לך", "חספא", "לא", "משכחת", "מרגניתא", "תותה"]
def paragraph4 : List String := ["אמר", "אביי", "מאי", "מרגניתא", "דלמא", "במקום", "שאין", "כותבין", "כתובה", "עסקינן", "דגט", "היינו", "כתובתה", "אבל", "במקום", "שכותבין", "כתובה", "אי", "נקיטא", "כתובה", "גביא", "אי", "לא", "לא", "גביא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev collectsByGet (holdsGet holdsKetubba : Bool) : Bool := holdsGet || holdsKetubba
abbrev collectsWhereWritten (placeWrites holdsKetubba : Bool) : Bool := !placeWrites || holdsKetubba

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 4 = ["רבי", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["לרבי", "יוחנן"]) else
  if p = «abaye» then decide ((words.drop 31).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 7 = ["הוציאה", "גט", "ואין", "עמו", "כתובה", "גובה", "כתובתה"]) ∧
    (collectsByGet true false = true ∧ collectsByGet false false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 41).take 3 = ["דגט", "היינו", "כתובתה"]) ∧
    (collectsWhereWritten false k = true ∧ collectsWhereWritten true false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.PearlUnderTheShard
