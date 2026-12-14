import VerifiedTalmud.Catalog
/-! 23a:4–7. He did so as the prophet Habakkuk had done, after most of Adar had passed without rain. Neither the trickle nor the furious rain whose every drop the Sages put at no less than a log. Afterward he refused to pray against an excess of good. -/
namespace Talmud.HoniAsksForTheRightRain
open Catalog

def paragraph4 : List String := ["מעשה", "ששלחו", "לחוני", "המעגל", "וכו':", "ת\"ר", "פעם", "אחת", "יצא", "רוב", "אדר", "ולא", "ירדו", "גשמים", "שלחו", "לחוני", "המעגל", "התפלל", "וירדו", "גשמים", "התפלל", "ולא", "ירדו", "גשמים", "עג", "עוגה", "ועמד", "בתוכה", "כדרך", "שעשה", "חבקוק", "הנביא", "שנאמר", "(חבקוק", "ב,", "א)", "על", "משמרתי", "אעמדה", "ואתיצבה", "על", "מצור", "וגו'"]
def paragraph5 : List String := ["אמר", "לפניו", "רבונו", "של", "עולם", "בניך", "שמו", "פניהם", "עלי", "שאני", "כבן", "בית", "לפניך", "נשבע", "אני", "בשמך", "הגדול", "שאיני", "זז", "מכאן", "עד", "שתרחם", "על", "בניך", "התחילו", "גשמים", "מנטפין", "אמרו", "לו", "תלמידיו", "רבי", "ראינוך", "ולא", "נמות", "כמדומין", "אנו", "שאין", "גשמים", "יורדין", "אלא", "להתיר", "שבועתך"]
def paragraph6 : List String := ["אמר", "לא", "כך", "שאלתי", "אלא", "גשמי", "בורות", "שיחין", "ומערות", "ירדו", "בזעף", "עד", "שכל", "טפה", "וטפה", "כמלא", "פי", "חבית", "ושיערו", "חכמים", "שאין", "טפה", "פחותה", "מלוג", "אמרו", "לו", "תלמידיו", "רבי", "ראינוך", "ולא", "נמות", "כמדומין", "אנו", "שאין", "גשמים", "יורדין", "אלא", "לאבד", "העולם"]
def paragraph7 : List String := ["אמר", "לפניו", "לא", "כך", "שאלתי", "אלא", "גשמי", "רצון", "ברכה", "ונדבה", "ירדו", "כתיקנן", "עד", "שעלו", "כל", "העם", "להר", "הבית", "מפני", "הגשמים", "אמרו", "לו", "רבי", "כשם", "שהתפללת", "שירדו", "כך", "התפלל", "וילכו", "להם", "אמר", "להם", "כך", "מקובלני", "שאין", "מתפללין", "על", "רוב", "הטובה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev drewCircle (prayed rainFell : Bool) := prayed && !rainFell
abbrev asAsked (trickling furious : Bool) := !trickling && !furious

def inPassage (p : Person) : Bool :=
  if p = «choni-hameagel1» then decide ((words.drop 15).take 3 = ["לחוני", "המעגל", "התפלל"]) else
  if p = «habakkuk» then decide ((words.drop 30).take 2 = ["חבקוק", "הנביא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «choni-hameagel1» = true ∧
     inPassage «habakkuk» = true ∧
     (words.drop 20).take 8 = ["התפלל", "ולא", "ירדו", "גשמים", "עג", "עוגה", "ועמד", "בתוכה"]) ∧
    (drewCircle true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t f : Bool) :
    (inPassage «choni-hameagel1» = true ∧
     inPassage «habakkuk» = true ∧
     (words.drop 67).take 3 = ["התחילו", "גשמים", "מנטפין"] ∧
     (words.drop 94).take 9 = ["ירדו", "בזעף", "עד", "שכל", "טפה", "וטפה", "כמלא", "פי", "חבית"] ∧
     (words.drop 130).take 4 = ["גשמי", "רצון", "ברכה", "ונדבה"]) ∧
    (asAsked t f = true ↔ t = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

end Talmud.HoniAsksForTheRightRain
