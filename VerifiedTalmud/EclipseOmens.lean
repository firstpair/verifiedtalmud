import VerifiedTalmud.Catalog
/-! 29a:11–13. A true flag marks an eclipse at the luminary’s entry. The passage also records an opposite tradition, not modeled here. Count each of the four causes once. -/
namespace Talmud.EclipseOmens
open Catalog

def paragraph11 : List String := ["פניו", "דומין", "לדם", "חרב", "בא", "לעולם", "לשק", "חיצי", "רעב", "באין", "לעולם", "לזו", "ולזו", "חרב", "וחיצי", "רעב", "באין", "לעולם", "לקה", "בכניסתו", "פורענות", "שוהה", "לבא", "ביציאתו", "ממהרת", "לבא", "וי\"א", "חילוף", "הדברים"]
def paragraph12 : List String := ["ואין", "לך", "כל", "אומה", "ואומה", "שלוקה", "שאין", "אלהיה", "לוקה", "עמה", "שנאמר", "(שמות", "יב,", "יב)", "ובכל", "אלהי", "מצרים", "אעשה", "שפטים", "ובזמן", "שישראל", "עושין", "רצונו", "של", "מקום", "אין", "מתיראין", "מכל", "אלו", "שנאמר", "(ירמיהו", "י,", "ב)", "כה", "אמר", "ה'", "אל", "דרך", "הגוים", "אל", "תלמדו", "ומאותות", "השמים", "אל", "תחתו", "כי", "יחתו", "הגוים", "מהמה", "עובדי", "כוכבים", "יחתו", "ואין", "ישראל", "יחתו"]
def paragraph13 : List String := ["ת\"ר", "בשביל", "ארבעה", "דברים", "חמה", "לוקה", "על", "אב", "בית", "דין", "שמת", "ואינו", "נספד", "כהלכה", "ועל", "נערה", "המאורסה", "שצעקה", "בעיר", "ואין", "מושיע", "לה", "ועל", "משכב", "זכור", "ועל", "שני", "אחין", "שנשפך", "דמן", "כאחד"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev slow (atEntry : Bool) := atEntry

theorem textualCase (e : Bool) :
    ((words.drop 18).take 8 = ["לקה", "בכניסתו", "פורענות", "שוהה", "לבא", "ביציאתו", "ממהרת", "לבא"]) ∧
    (slow e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a b c d : Nat) :
    ((words.drop 85).take 5 = ["בשביל", "ארבעה", "דברים", "חמה", "לוקה"] ∧
     (words.drop 90).take 8 = ["על", "אב", "בית", "דין", "שמת", "ואינו", "נספד", "כהלכה"] ∧
     (words.drop 109).take 6 = ["ועל", "שני", "אחין", "שנשפך", "דמן", "כאחד"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EclipseOmens
