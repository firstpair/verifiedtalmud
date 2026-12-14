import VerifiedTalmud.Catalog
/-! 19a:6–8. The first flag marks a communal trouble and the second that it is an excess of rain. Number the dripping rain, the furious rain and the rain as requested from zero to two. -/
namespace Talmud.ChoniThreeRains
open Catalog

def paragraph6 : List String := ["על", "כל", "צרה", "שלא", "תבא", "על", "הצבור", "מתריעין", "עליהן", "חוץ", "מרוב", "גשמים", "מעשה", "שאמרו", "לו", "לחוני", "המעגל", "התפלל", "שירדו", "גשמים", "אמר", "להם", "צאו", "והכניסו", "תנורי", "פסחים", "בשביל", "שלא", "ימוקו", "התפלל", "ולא", "ירדו", "גשמים"]
def paragraph7 : List String := ["מה", "עשה", "עג", "עוגה", "ועמד", "בתוכה", "ואמר", "לפניו", "רבש\"ע", "בניך", "שמו", "פניהם", "עלי", "שאני", "כבן", "בית", "לפניך", "נשבע", "אני", "בשמך", "הגדול", "שאיני", "זז", "מכאן", "עד", "שתרחם", "על", "בניך", "התחילו", "גשמים", "מנטפין", "אמר", "לא", "כך", "שאלתי", "אלא", "גשמי", "בורות", "שיחין", "ומערות", "התחילו", "לירד", "בזעף", "אמר", "לא", "כך", "שאלתי", "אלא", "גשמי", "רצון", "ברכה", "ונדבה"]
def paragraph8 : List String := ["ירדו", "כתיקנן", "עד", "שיצאו", "ישראל", "מירושלים", "להר", "הבית", "מפני", "הגשמים", "באו", "ואמרו", "לו", "כשם", "שהתפללת", "עליהם", "שירדו", "כך", "התפלל", "שילכו", "להן", "אמר", "להם", "צאו", "וראו", "אם", "נמחית", "אבן", "הטועין"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev sound (trouble excessRain : Bool) := trouble && !excessRain

def inPassage (p : Person) : Bool :=
  if p = «choni-hameagel1» then decide ((words.drop 15).take 2 = ["לחוני", "המעגל"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «choni-hameagel1» = true ∧
     (words.drop 9).take 3 = ["חוץ", "מרוב", "גשמים"]) ∧
    (sound true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (stage : Nat) :
    (inPassage «choni-hameagel1» = true ∧
     (words.drop 69).take 4 = ["גשמי", "בורות", "שיחין", "ומערות"] ∧
     (words.drop 81).take 4 = ["גשמי", "רצון", "ברכה", "ונדבה"]) ∧
    (stage < 3 → stage = 0 ∨ stage = 1 ∨ stage = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ChoniThreeRains
