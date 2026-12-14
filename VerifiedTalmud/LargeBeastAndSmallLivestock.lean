import VerifiedTalmud.Catalog
/-! 16b:10–12. The flags mark the report in Shmuel’s name and the report in Rav’s name. Rabbi Zeira, Rav Asi, Rabba bar Yirmeya, Rav Ḥama bar Gurya and Rav. The Rav Asi whom Rabbi Zeira met in the Land of Israel is taken as Rabbi Asi. -/
namespace Talmud.LargeBeastAndSmallLivestock
open Catalog

def paragraph10 : List String := ["כי", "אתאי", "לקורקוניא", "אשכחתיה", "לרב", "חייא", "בר", "אשי", "ויתיב", "וקאמר", "משמיה", "דשמואל", "חיה", "גסה", "הרי", "היא", "כבהמה", "דקה", "לפירכוס", "אמינא", "ש\"מ", "משמיה", "דשמואל", "איתמר", "כי", "אתאי", "לסורא", "אשכחתיה", "לרבה", "בר", "ירמיה", "דיתיב", "וקא\"ל", "משמיה", "דרב", "חיה", "גסה", "הרי", "היא", "כבהמה", "דקה", "לפירכוס", "אמינא", "ש\"מ", "איתמר", "משמיה", "דרב", "ואיתמר", "משמיה", "דשמואל"]
def paragraph11 : List String := ["כי", "סליקת", "להתם", "אשכחתיה", "לרב", "אסי", "דיתיב", "וקאמר", "אמר", "רב", "חמא", "בר", "גוריא", "משמיה", "דרב", "חיה", "גסה", "הרי", "היא", "כבהמה", "דקה", "לפירכוס", "אמרי", "ליה", "ולא", "סבר", "לה", "מר", "דמאן", "מרא", "דשמעתתא", "רבה", "בר", "ירמיה", "א\"ל", "פתיא", "אוכמא", "מינאי", "ומינך", "תסתיים", "שמעתא"]
def paragraph12 : List String := ["איתמר", "נמי", "א\"ר", "זירא", "אמר", "רב", "אסי", "אמר", "רבה", "בר", "ירמיה", "אמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב", "חיה", "גסה", "הרי", "היא", "כבהמה", "דקה", "לפירכוס:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev stated (inShmuelsName inRavsName : Bool) := inShmuelsName && inRavsName
abbrev chain : List String := ["זירא", "אסי", "רבה בר ירמיה", "חמא בר גוריא", "רב"]

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 4).take 4 = ["לרב", "חייא", "בר", "אשי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 3 = ["משמיה", "דשמואל", "חיה"]) else
  if p = «rabba-bar-yirmeya» then decide ((words.drop 28).take 3 = ["לרבה", "בר", "ירמיה"]) else
  if p = «rav» then decide ((words.drop 33).take 3 = ["משמיה", "דרב", "חיה"]) else
  if p = «rabbi-assi» then decide ((words.drop 54).take 3 = ["לרב", "אסי", "דיתיב"]) else
  if p = «rav-hama-b-gurya» then decide ((words.drop 59).take 4 = ["רב", "חמא", "בר", "גוריא"]) else
  if p = «rav-zera» then decide ((words.drop 94).take 4 = ["זירא", "אמר", "רב", "אסי"]) else
  false

theorem textualCase (s r : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabba-bar-yirmeya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 44).take 6 = ["איתמר", "משמיה", "דרב", "ואיתמר", "משמיה", "דשמואל"]) ∧
    (stated s r = true ↔ (s = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence  :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabba-bar-yirmeya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 95).take 14 = ["אמר", "רב", "אסי", "אמר", "רבה", "בר", "ירמיה", "אמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב"]) ∧
    (chain.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LargeBeastAndSmallLivestock
