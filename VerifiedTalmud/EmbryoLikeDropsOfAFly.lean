import VerifiedTalmud.Catalog
/-! 25a:24–26. Two eyes in Abba Shaul’s description and two nostrils in Rabbi Ḥiyya’s. The flags record that the face is formed and that arms and legs are shaped. -/
namespace Talmud.EmbryoLikeDropsOfAFly
open Catalog

def paragraph24 : List String := ["ואם", "היה", "מרוקם", "וכו'", "תנו", "רבנן", "איזהו", "שפיר", "מרוקם", "אבא", "שאול", "אומר", "תחלת", "ברייתו", "מראשו", "ושתי", "עיניו", "כשתי", "טיפין", "של", "זבוב", "תני", "רבי", "חייא", "מרוחקין", "זה", "מזה", "שני", "חוטמין", "כשתי", "טיפים", "של", "זבוב"]
def paragraph25 : List String := ["תני", "רבי", "חייא", "ומקורבין", "זה", "לזה", "ופיו", "מתוח", "כחוט", "השערה", "וגויתו", "כעדשה", "ואם", "היתה", "נקבה", "נדונה", "כשעורה", "לארכה"]
def paragraph26 : List String := ["וחתוך", "ידים", "ורגלים", "אין", "לו", "ועליו", "מפורש", "בקבלה", "(איוב", "י,", "י)", "הלא", "כחלב", "תתיכני", "וכגבינה", "תקפיאני", "עור", "ובשר", "תלבישני", "ועצמות", "וגידים", "תסוככני", "חיים", "וחסד", "עשית", "עמדי", "ופקודתך", "שמרה", "רוחי"]

def words : List String := paragraph24 ++ paragraph25 ++ paragraph26
abbrev flyDrops (eyes nostrils : Nat) : Nat := eyes + nostrils
abbrev earlyStage (faceDrawn limbsShaped : Bool) := faceDrawn && !limbsShaped

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 9).take 3 = ["אבא", "שאול", "אומר"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 21).take 4 = ["תני", "רבי", "חייא", "מרוחקין"]) else
  false

theorem textualCase (e n : Nat) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 15).take 6 = ["ושתי", "עיניו", "כשתי", "טיפין", "של", "זבוב"]) ∧
    (e = 2 → n = 2 → flyDrops e n = 4) := by
  refine ⟨by decide, ?_⟩
  unfold flyDrops
  omega

theorem consequence (f l : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 51).take 5 = ["וחתוך", "ידים", "ורגלים", "אין", "לו"]) ∧
    (earlyStage f l = true ↔ f = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

end Talmud.EmbryoLikeDropsOfAFly
