import VerifiedTalmud.Catalog
/-! 9b:11, 9b:14. Rabbi Yehuda distinguishes ladder types. The visible dovecote can explain a local permission without changing the earth rule, providing an alternative to reversing the positions ascribed by Rabbi Yoḥanan. The answer continued onto 10a limits covering to an embedded shovel. Without advance handling, mere designation fails the stricter bird test even when the shovel condition is met. -/
namespace Talmud.TwoWaysToAvoidReversingTheSchools
open Catalog

def paragraph11 : List String := ["ואי", "נמי", "עד", "כאן", "לא", "קאמרי", "בית", "הלל", "הכא", "אלא", "דשובכו", "מוכיח", "עליו", "אבל", "התם", "לא"]
def paragraph14 : List String := ["ודלמא", "לא", "היא", "עד", "כאן", "לא", "אמרי", "ב\"ש", "אלא", "היכא", "דאיכא", "דקר", "נעוץ"]
def context9bp10 : List String := ["אמר", "רבי", "יוחנן", "מוחלפת", "השיטה", "ממאי", "דלמא", "עד", "כאן", "לא", "קאמרי", "ב\"ש", "התם", "אלא", "היכא", "דאיכא", "דקר", "נעוץ", "אבל", "היכא", "דליכא", "דקר", "נעוץ", "לא"]
def context9bp2 : List String := ["אמר", "רבי", "יהודה", "במה", "דברים", "אמורים", "בסולם", "של", "שובך", "אבל", "בסולם", "של", "עליה", "דברי", "הכל", "אסור", "ר'", "דוסא", "אומר", "מטהו", "מחלון", "לחלון", "אחרים", "אומרים", "משום", "רבי", "דוסא", "אף", "מדדין", "בו"]
def context9bp9 : List String := ["ורמינהי", "השוחט", "חיה", "ועוף", "ביום", "טוב", "ב\"ש", "אומרים", "יחפור", "בדקר", "ויכסה", "וב\"ה", "אומרים", "לא", "ישחוט", "אא\"כ", "היה", "לו", "עפר", "מוכן", "מבעוד", "יום"]
def context9bp12 : List String := ["אלא", "אי", "קשיא", "הא", "קשיא", "בית", "שמאי", "אומרים", "לא", "יטול", "אלא", "אם", "כן", "נענע", "מבעוד", "יום", "וב\"ה", "אומרים", "עומד", "ואומר", "זה", "וזה", "אני", "נוטל"]
def context10ap1 : List String := ["אבל", "היכא", "דליכא", "דקר", "נעוץ", "לא", "אי", "נמי", "עד", "כאן", "לא", "קאמרי", "בית", "הלל", "הכא", "אלא", "כיון", "דמוקצה", "הוא", "בעומד", "ואומר", "זה", "וזה", "אני", "נוטל", "סגי", "אבל", "התם", "לא"]
def words : List String := paragraph11 ++ paragraph14

def ladder (purposeClear : Bool) := purposeClear
def dig (embedded : Bool) := embedded
def takeBird (moved designated stringent : Bool) :=
  moved || (designated && !stringent)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context9bp10.drop 0).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context9bp2.drop 0).take 3 = ["אמר", "רבי", "יהודה"]) else
  false

theorem visibleUse (prepared : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context9bp9.drop 15).take 7 = ["אא\"כ", "היה", "לו", "עפר", "מוכן", "מבעוד", "יום"] ∧
     (words.drop 10).take 6 = ["דשובכו", "מוכיח", "עליו", "אבל", "התם", "לא"]) ∧
    ((ladder true ≠ dig prepared ↔ prepared = false) ∧ ladder false = false) := by
  refine ⟨by decide, ?_⟩
  cases prepared <;> decide

theorem embedded (planted designated : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context9bp12.drop 13).take 3 = ["נענע", "מבעוד", "יום"] ∧
     (context10ap1.drop 0).take 6 = ["אבל", "היכא", "דליכא", "דקר", "נעוץ", "לא"] ∧
     (words.drop 19).take 10 = ["עד", "כאן", "לא", "אמרי", "ב\"ש", "אלא", "היכא", "דאיכא", "דקר", "נעוץ"]) ∧
    (dig planted ≠ takeBird false designated true ↔ planted = true) := by
  refine ⟨by decide, ?_⟩
  cases planted <;> cases designated <;> decide

end Talmud.TwoWaysToAvoidReversingTheSchools
