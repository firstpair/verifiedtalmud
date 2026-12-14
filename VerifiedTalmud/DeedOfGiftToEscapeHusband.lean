import VerifiedTalmud.Catalog
/-! 79a:3–5. She writes a deed of gift to others, and he cannot void it. In this baraita רשב"ג is taken as the (ii) entry; the flags mark the Rabbis’ view and a deed “from today and when I wish”. If he wishes he may laugh at her deed, unless she wrote “from today, and whenever I wish”. -/
namespace Talmud.DeedOfGiftToEscapeHusband
open Catalog

def paragraph3 : List String := ["א\"ל", "רבא", "לרב", "נחמן", "טעמא", "מאי", "דלא", "שביק", "איניש", "נפשיה", "ויהיב", "לאחריני", "ה\"מ", "לאחריני", "אבל", "לברתה", "יהיבא", "אפ\"ה", "במקום", "ברתה", "נפשה", "עדיפא", "לה"]
def paragraph4 : List String := ["מיתיבי", "הרוצה", "שתבריח", "נכסיה", "מבעלה", "כיצד", "היא", "עושה", "כותבת", "שטר", "פסים", "לאחרים", "דברי", "רשב\"ג"]
def paragraph5 : List String := ["וחכ\"א", "רצה", "מצחק", "בה", "עד", "שתכתוב", "לו", "מהיום", "ולכשארצה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev husbandCanVoid (rabbisView wroteFromToday : Bool) : Bool := rabbisView && !wroteFromToday

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["לרב", "נחמן"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 36).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 31).take 6 = ["כותבת", "שטר", "פסים", "לאחרים", "דברי", "רשב\"ג"]) ∧
    (husbandCanVoid false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 38).take 8 = ["רצה", "מצחק", "בה", "עד", "שתכתוב", "לו", "מהיום", "ולכשארצה"]) ∧
    (husbandCanVoid true false = true ∧ husbandCanVoid true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeedOfGiftToEscapeHusband
