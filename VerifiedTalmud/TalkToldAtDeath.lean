import VerifiedTalmud.Catalog
/-! 5b:7–8. The first flag marks superfluous talk, the second that it passed between husband and wife. The word “even” makes the second flag irrelevant. Rabbi Ila, who heard the verse, is not named because the Hebrew does not settle which sage of that name he is. The first flag records that Rav himself chatted with his wife, the second that the teaching counts such talk against a person. The objection needs both. Rav Kahana has namesakes and is not named. -/
namespace Talmud.TalkToldAtDeath
open Catalog

def paragraph7 : List String := ["רבי", "אילא", "הוה", "סליק", "בדרגא", "דבי", "רבה", "בר", "שילא", "שמעיה", "לינוקא", "דהוה", "קא", "קרי", "(עמוס", "ד,", "יג)", "כי", "הנה", "יוצר", "הרים", "ובורא", "רוח", "ומגיד", "לאדם", "מה", "שיחו", "אמר", "עבד", "שרבו", "מגיד", "לו", "מה", "שיחו", "תקנה", "יש", "לו", "מאי", "מה", "שיחו", "אמר", "רב", "אפילו", "שיחה", "יתירה", "שבין", "איש", "לאשתו", "מגידים", "לו", "לאדם", "בשעת", "מיתה"]
def paragraph8 : List String := ["איני", "והא", "רב", "כהנא", "הוה", "גני", "תותי", "פורייה", "דרב", "ושמעיה", "דסח", "וצחק", "ועשה", "צרכיו", "אמר", "דמי", "פומיה", "דרב", "כמאן", "דלא", "טעים", "ליה", "תבשילא", "אמר", "ליה", "כהנא", "פוק", "לאו", "אורח", "ארעא"]

def words : List String := paragraph7 ++ paragraph8
abbrev reckoned (superfluous betweenSpouses : Bool) := superfluous
abbrev difficulty (ravChatted teachingCountsIt : Bool) := ravChatted && teachingCountsIt

def inPassage (p : Person) : Bool :=
  if p = «rabba-bar-sheila» then decide ((words.drop 6).take 3 = ["רבה", "בר", "שילא"]) else
  if p = «rav» then decide ((words.drop 40).take 3 = ["אמר", "רב", "אפילו"]) else
  false

theorem textualCase (x s : Bool) :
    (inPassage «rabba-bar-sheila» = true ∧
     inPassage «rav» = true ∧
     (words.drop 42).take 11 = ["אפילו", "שיחה", "יתירה", "שבין", "איש", "לאשתו", "מגידים", "לו", "לאדם", "בשעת", "מיתה"]) ∧
    (reckoned x s = true ↔ x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases s <;> decide

theorem consequence (c t : Bool) :
    (inPassage «rabba-bar-sheila» = true ∧
     inPassage «rav» = true ∧
     (words.drop 78).take 5 = ["כהנא", "פוק", "לאו", "אורח", "ארעא"]) ∧
    (difficulty c t = true ↔ c = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

end Talmud.TalkToldAtDeath
