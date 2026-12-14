import VerifiedTalmud.Catalog
/-! 60b:3–5. Outside its time, for its own purpose it is invalid and for another purpose (as a peace offering) valid; the dilemma is the mixed intent. That the other purpose does not override the own purpose, so the mixed case is invalid; Rabbi Yirmeya rejected the comparison. -/
namespace Talmud.PaschalLambSlaughteredOutOfSeason
open Catalog

def paragraph3 : List String := ["איבעיא", "להו", "פסח", "ששחטו", "בשאר", "ימות", "השנה", "לשמו", "ושלא", "לשמו", "מהו", "מי", "אתי", "שלא", "לשמו", "ומפיק", "ליה", "מידי", "לשמו", "ומכשיר", "ליה", "או", "לא"]
def paragraph4 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "אמריתא", "לשמעתא", "קמיה", "דר'", "ירמיה", "הואיל", "ולשמו", "מכשירו", "בזמנו", "ושלא", "לשמו", "מכשירו", "שלא", "בזמנו", "מה", "לשמו", "המכשירו", "בזמנו", "אין", "מוציאו", "מידי", "שלא", "לשמו", "אף", "שלא", "לשמו", "המכשירו", "שלא", "בזמנו", "אין", "מוציאו", "מידי", "לשמו", "ופסול"]
def paragraph5 : List String := ["ואמר", "לי", "לא", "אם", "אמרת", "בשלא", "לשמו", "שכן", "נוהג", "בכל", "הזבחים", "תאמר", "בלשמו", "שכן", "אינו", "נוהג", "בכל", "הזבחים", "אלא", "בפסח", "בלבד"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev validOutOfTime (ownPurpose otherPurpose : Bool) : Bool := otherPurpose && !ownPurpose

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 25).take 3 = ["רב", "דימי", "אמר"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 32).take 3 = ["ירמיה", "הואיל", "ולשמו"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 2).take 9 = ["פסח", "ששחטו", "בשאר", "ימות", "השנה", "לשמו", "ושלא", "לשמו", "מהו"]) ∧
    (validOutOfTime false true = true ∧ validOutOfTime true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 51).take 11 = ["אף", "שלא", "לשמו", "המכשירו", "שלא", "בזמנו", "אין", "מוציאו", "מידי", "לשמו", "ופסול"]) ∧
    (validOutOfTime true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PaschalLambSlaughteredOutOfSeason
