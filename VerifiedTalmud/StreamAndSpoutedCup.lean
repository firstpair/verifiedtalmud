import VerifiedTalmud.Catalog
/-! 72b:10–11. The flag records that all the wine is drawn through the siphon. The question was put to Rava by Rav Pappa, by Rav Adda bar Mattana or by Ravina. The flag records that the Jew stopped drinking first. Rabba bar Rav Huna’s permission at the Exilarch’s house follows. -/
namespace Talmud.StreamAndSpoutedCup
open Catalog

def paragraph10 : List String := ["א\"ל", "רב", "פפא", "לרבא", "וא\"ל", "רב", "אדא", "בר", "מתנה", "לרבא", "ואמרי", "לה", "רבינא", "לרבא", "במאי", "בנצוק", "שמעת", "מינה", "נצוק", "חיבור", "שאני", "התם", "דכולי", "חמרא", "אגישתא", "ובת", "גישתא", "גריר"]
def paragraph11 : List String := ["אמר", "מר", "זוטרא", "בריה", "דרב", "נחמן", "קנישקנין", "שרי", "וה\"מ", "דקדים", "פסק", "ישראל", "אבל", "קדם", "פסק", "עובד", "כוכבים", "לא", "רבה", "בר", "רב", "הונא", "איקלע", "לבי", "ריש", "גלותא", "שרא", "להו", "למשתא", "בקנישקנין"]

def words : List String := paragraph10 ++ paragraph11
abbrev siphonCase (drawsAll : Bool) := drawsAll
abbrev cupPermitted (jewStoppedFirst : Bool) := jewStoppedFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  if p = «rava» then decide ((words.drop 9).take 2 = ["לרבא", "ואמרי"]) else
  if p = «rav-adda-b-matna» then decide ((words.drop 6).take 3 = ["אדא", "בר", "מתנה"]) else
  if p = «mar-zutra-b-rav-nachman» then decide ((words.drop 29).take 5 = ["מר", "זוטרא", "בריה", "דרב", "נחמן"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 46).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     inPassage «mar-zutra-b-rav-nachman» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 20).take 8 = ["שאני", "התם", "דכולי", "חמרא", "אגישתא", "ובת", "גישתא", "גריר"]) ∧
    (siphonCase a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (j : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     inPassage «mar-zutra-b-rav-nachman» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 36).take 4 = ["וה\"מ", "דקדים", "פסק", "ישראל"] ∧
     (words.drop 40).take 6 = ["אבל", "קדם", "פסק", "עובד", "כוכבים", "לא"]) ∧
    (cupPermitted j = true ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.StreamAndSpoutedCup
