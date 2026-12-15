import VerifiedTalmud.Catalog
/-! 85b:9–10. The first flag marks the chariot of Rabbi Ḥiyya, the second a Sage of the academy. He may gaze at all except Rabbi Ḥiyya’s chariot. The story is told by Rav Ḥaviva from Rav Ḥaviva bar Surmakei, who has no catalog entry. The first flag marks that he prostrated himself at Rabbi Ḥiyya’s burial cave, the second that he said he recited Rabbi Ḥiyya’s baraitot; with both he was healed. -/
namespace Talmud.TheChariotOfRabbiChiyya
open Catalog

def paragraph9 : List String := ["אמר", "רב", "חביבא", "אשתעי", "לי", "רב", "חביבא", "בר", "סורמקי", "חזי", "ליה", "ההוא", "מרבנן", "דהוה", "שכיח", "אליהו", "גביה", "דלצפרא", "הוו", "שפירן", "עיניה", "ולאורתא", "דמיין", "כדמיקלין", "בנורא", "אמרי", "ליה", "מאי", "האי", "ואמר", "לי", "דאמרי", "ליה", "לאליהו", "אחוי", "לי", "רבנן", "כי", "סלקי", "למתיבתא", "דרקיע", "אמר", "לי", "בכולהו", "מצית", "לאסתכולי", "בהו", "לבר", "מגוהרקא", "דר'", "חייא", "דלא", "תסתכל", "ביה", "מאי", "סימנייהו", "בכולהו", "אזלי", "מלאכי", "כי", "סלקי", "ונחתי", "לבר", "מגוהרקא", "דר'", "חייא", "דמנפשיה", "סליק", "ונחית"]
def paragraph10 : List String := ["לא", "מצאי", "לאוקמא", "אנפשאי", "אסתכלי", "בה", "אתו", "תרי", "בוטיטי", "דנורא", "ומחיוהו", "לההוא", "גברא", "וסמינהו", "לעיניה", "למחר", "אזלי", "אשתטחי", "אמערתיה", "אמינא", "מתנייתא", "דמר", "מתנינא", "ואתסאי"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayGaze (isChiyyasChariot sageInHeaven : Bool) : Bool := sageInHeaven && !isChiyyasChariot
abbrev healed (prostrated recitedHisTeachings : Bool) : Bool := prostrated && recitedHisTeachings

def inPassage (p : Person) : Bool :=
  if p = «rav-haviva» then decide ((words.drop 0).take 3 = ["אמר", "רב", "חביבא"]) else
  if p = «elijah» then decide ((words.drop 33).take 1 = ["לאליהו"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 49).take 2 = ["דר'", "חייא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-haviva» = true ∧
     inPassage «elijah» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 43).take 4 = ["בכולהו", "מצית", "לאסתכולי", "בהו"]) ∧
    (mayGaze false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-haviva» = true ∧
     inPassage «elijah» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 89).take 4 = ["מתנייתא", "דמר", "מתנינא", "ואתסאי"]) ∧
    (healed true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheChariotOfRabbiChiyya
