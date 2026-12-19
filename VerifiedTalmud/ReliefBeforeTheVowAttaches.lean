import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 90b:1, 90b:2–3, 90b:5–6. On the version Ravina received from Mareimar in Rav Pappi’s name, a spoken but not yet operative vow is enough to seek release. This version is challenged below. If first has no independent identifier, the chronological order can be used to name the vows either way. A vow and a nazirite undertaking supply distinct identifiers in the later objection. Keep the original order of claims. Evidence, persuasion and annulment confined to the husband’s share replace a single automatic response. -/
namespace Talmud.ReliefBeforeTheVowAttaches
open Catalog

def paragraph1 : List String := ["למימרא", "דלא", "הוה", "ביה", "מעשה"]
def paragraph2 : List String := ["מיתיבי", "קונם", "שאיני", "נהנה", "לפלוני", "ולמי", "שנשאל", "עליו", "נשאל", "על", "הראשון", "ואח\"כ", "נשאל", "על", "השני", "אמאי", "אי", "בעי", "על", "האי", "ניתשיל", "ברישא", "ואי", "בעי", "על", "האי", "ניתשיל", "ברישא"]
def paragraph3 : List String := ["מי", "יודע", "הי", "ראשון", "והי", "שני"]
def paragraph5 : List String := ["מתני׳", "בראשונה", "היו", "אומרים", "שלש", "נשים", "יוצאות", "ונוטלות", "כתובה", "האומרת", "טמאה", "אני", "לך", "שמים", "ביני", "לבינך", "ונטולה", "אני", "מן", "היהודים"]
def paragraph6 : List String := ["חזרו", "לומר", "שלא", "תהא", "אשה", "נותנת", "עיניה", "באחר", "ומקלקלת", "על", "בעלה", "האומרת", "טמאה", "אני", "לך", "תביא", "ראיה", "לדבריה", "השמים", "ביני", "לבינך", "יעשו", "דרך", "בקשה", "ונטולה", "אני", "מן", "היהודים", "יפר", "לחלקו", "ותהא", "משמשתו", "ותהא", "נטולה", "מן", "היהודים"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph5 ++ paragraph6
def context90ap8 : List String := ["אמר", "רבינא", "אמר", "לי", "מרימר", "הכי", "אמר", "אבוך", "משמיה", "דרב", "פפי", "מחלוקת", "בהפרה", "אבל", "בשאלה", "דברי", "הכל", "מפר", "ואע\"פ", "שלא", "חל", "נדר", "דכתיב", "לא", "יחל", "דברו"]
def context90bp4 : List String := ["מיתיבי", "קונם", "שאיני", "נהנה", "והריני", "נזיר", "לכשאשאל", "עליו", "נשאל", "על", "נדרו", "ואח\"כ", "נשאל", "על", "נזרו", "ואמאי", "אי", "בעי", "על", "נדרו", "ניתשיל", "ברישא", "ואי", "בעי", "על", "נזרו", "ניתשיל", "ברישא", "תיובתא"]
def ask (spoken active before : Bool) := spoken && (active || before)
def ordered (firstNamed firstInTime : Bool) := firstNamed == firstInTime
def initialCases : List String := ["impurity","private matter","vow"]
def remedies : List String := ["evidence","persuasion","limited annulment"]
def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context90ap8.drop 0).take 2 = ["אמר", "רבינא"]) else
  if p = «mareimar» then decide ((context90ap8.drop 2).take 3 = ["אמר", "לי", "מרימר"]) else
  if p = «rav-pappi» then decide ((context90ap8.drop 8).take 3 = ["משמיה", "דרב", "פפי"]) else
  false

theorem priorSpeech  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «rav-pappi» = true ∧
     (words.drop 0).take 5 = ["למימרא", "דלא", "הוה", "ביה", "מעשה"]) ∧
    (ask true false true ≠ ask true false false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem whichFirst (x : Bool) :
    ((words.drop 13).take 3 = ["נשאל", "על", "הראשון"] ∧
     (words.drop 33).take 6 = ["מי", "יודע", "הי", "ראשון", "והי", "שני"]) ∧
    (((context90bp4.drop 11).take 4 = ["ואח\"כ", "נשאל", "על", "נזרו"]) ∧ (ordered x x = true ∧ ordered x (!x) = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem newResponses  :
    ((words.drop 43).take 5 = ["שלש", "נשים", "יוצאות", "ונוטלות", "כתובה"] ∧
     (words.drop 74).take 3 = ["תביא", "ראיה", "לדבריה"] ∧
     (words.drop 80).take 3 = ["יעשו", "דרך", "בקשה"] ∧
     (words.drop 87).take 2 = ["יפר", "לחלקו"]) ∧
    (initialCases.length = remedies.length ∧ remedies.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReliefBeforeTheVowAttaches
