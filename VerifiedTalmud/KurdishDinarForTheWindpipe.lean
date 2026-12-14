import VerifiedTalmud.Catalog
/-! 54b:4–5. The first flag marks a missing piece of the windpipe, the second a hole smaller than a Kurdish dinar. Ze’iri gives the Kurdish dinar as the measure. The first flag marks a craftsman, the second that he is busy at his work. Rabbi Hana the money changer reports that Bar Nappaha, Rabbi Yohanan, told him to sit: craftsmen at work may not stand for scholars. -/
namespace Talmud.KurdishDinarForTheWindpipe
open Catalog

def paragraph4 : List String := ["עד", "כמה", "תחסר", "[וכו']:", "אמר", "זעירי", "אתון", "דלא", "מיתחמי", "לכון", "שיעורא", "שיעוריה", "בדינרא", "קורדינאה", "והוי", "כפשיטא", "זוטרתי", "ומשתכחא", "ביני", "פשיטי", "דפומבדיתא"]
def paragraph5 : List String := ["אמר", "רבי", "חנא", "פתוראה", "עילא", "מינאי", "הוה", "קאי", "בר", "נפחא", "ובעא", "מיני", "דינרא", "קורדינאה", "לשערי", "ביה", "טריפתא", "ובעי", "למיקם", "מקמיה", "ולא", "שבקני", "אמר", "לי", "שב", "בני", "שב", "אין", "בעלי", "אומניות", "רשאין", "לעמוד", "מפני", "תלמידי", "חכמים", "בשעה", "שעסוקין", "במלאכתם"]

def words : List String := paragraph4 ++ paragraph5
abbrev windpipeKosher (missingPiece smallerThanDinar : Bool) : Bool := !missingPiece || smallerThanDinar
abbrev mayStand (craftsman atWork : Bool) : Bool := !(craftsman && atWork)

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 4).take 3 = ["אמר", "זעירי", "אתון"]) else
  if p = «rabbi-chana-petoraah» then decide ((words.drop 22).take 3 = ["רבי", "חנא", "פתוראה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 2 = ["בר", "נפחא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «zeiri» = true ∧
     inPassage «rabbi-chana-petoraah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 3 = ["שיעוריה", "בדינרא", "קורדינאה"]) ∧
    (windpipeKosher true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «zeiri» = true ∧
     inPassage «rabbi-chana-petoraah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 48).take 11 = ["אין", "בעלי", "אומניות", "רשאין", "לעמוד", "מפני", "תלמידי", "חכמים", "בשעה", "שעסוקין", "במלאכתם"]) ∧
    (mayStand true w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.KurdishDinarForTheWindpipe
