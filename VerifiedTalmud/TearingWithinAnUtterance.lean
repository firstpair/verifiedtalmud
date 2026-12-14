import VerifiedTalmud.Catalog
/-! 87a:5–8. The first flag marks a garment torn for a relative other than the one who died, the second that the error came to light within the time of an utterance. Within that time the tearing counts; afterwards it does not. The first flag marks a retraction within that time, the second one of the four exceptions: blasphemer, idolater, betrothal and divorce. Otherwise the retraction is treated as part of the speech, as Rabbi Shimon ben Pazi reports in the name of Rabbi Yehoshua ben Levi and Bar Kappara. -/
namespace Talmud.TearingWithinAnUtterance
open Catalog

def paragraph5 : List String := ["רב", "אשי", "אמר", "כאן", "בתוך", "כדי", "דבור", "כאן", "לאחר", "כדי", "דבור"]
def paragraph6 : List String := ["הא", "דקאמרת", "יצא", "ידי", "קריעה", "שנמצא", "בנו", "בתוך", "כדי", "דבור", "הא", "דאמרת", "לא", "יצא", "ידי", "קריעה", "לאחר", "כדי", "דבור"]
def paragraph7 : List String := ["והתניא", "מי", "שיש", "לו", "חולה", "בתוך", "ביתו", "ונתעלף", "וכמדומה", "שמת", "וקרע", "ואחר", "כך", "מת", "לא", "יצא", "ידי", "קריעה", "אמר", "ר'", "שמעון", "בן", "פזי", "אמר", "רבי", "יהושע", "בן", "לוי", "משום", "בר", "קפרא", "לא", "שנו", "אלא", "שמת", "לאחר", "כדי", "דיבור", "אבל", "בתוך", "כדי", "דיבור", "כדבור", "דמי"]
def paragraph8 : List String := ["והילכתא", "תוך", "כדי", "דבור", "כדבור", "דמי", "חוץ", "ממגדף", "ועובד", "עבודת", "כוכבים", "ומקדש", "ומגרש"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev fulfilled (wrongRelative withinUtterance : Bool) := !wrongRelative || withinUtterance
abbrev retractable (withinUtterance exception : Bool) := withinUtterance && !exception

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «rabbi-shimon-b-pazzi» then decide ((words.drop 48).take 5 = ["אמר", "ר'", "שמעון", "בן", "פזי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 54).take 4 = ["רבי", "יהושע", "בן", "לוי"]) else
  if p = «bar-kappara» then decide ((words.drop 58).take 3 = ["משום", "בר", "קפרא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 3).take 8 = ["כאן", "בתוך", "כדי", "דבור", "כאן", "לאחר", "כדי", "דבור"]) ∧
    (fulfilled true true = true ∧ fulfilled true false = false ∧ fulfilled false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w e : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 80).take 7 = ["חוץ", "ממגדף", "ועובד", "עבודת", "כוכבים", "ומקדש", "ומגרש"]) ∧
    (retractable true false = true ∧ retractable w true = false ∧ retractable false e = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases e <;> decide

end Talmud.TearingWithinAnUtterance
