import VerifiedTalmud.Catalog
/-! 53b:24. Rav Naḥman bar Yitzḥak contrasts a device preventing mating with one facilitating it. Under the proposed explanation, exposing rather than covering the tail supplies the opposite effect. Test the aligned gloss on the spelling. Ignore the vowel letters in this pair, take the first three remaining consonants and substitute ḥet for tav as proposed. This checks just the wordplay. -/
namespace Talmud.TheWordForTheExposedTail
open Catalog

def words : List String := ["מאי", "משמע", "דהאי", "שחוזות", "לישנא", "דגלויי", "הוא", "דכתיב", "(משלי", "ז,", "י)", "והנה", "אשה", "לקראתו"]
def context53bp23 : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "עור", "שקושרין", "להן", "תחת", "זכרותן", "כדי", "שלא", "יעלו", "על", "הנקבות", "ממאי", "מדקתני", "סיפא", "והרחלים", "יוצאות", "שחוזות", "מאי", "שחוזות", "שאוחזין", "האליה", "שלהן", "למעלה", "כדי", "שיעלו", "עליהן", "זכרים", "רישא", "כדי", "שלא", "יעלו", "על", "הנקבות", "וסיפא", "כדי", "שיעלו", "עליהן", "זכרים"]
def context54ap1 : List String := ["שית", "זונה", "ונצורת", "לב:"]


def frame (word : String) := word.toList.filter (fun c => c != 'ו' && c != 'י' && c != 'ה' && c != ' ')
def exchange (c : Char) := if c = 'ת' then 'ח' else c

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((context53bp23.drop 0).take 5 = ["רב", "נחמן", "בר", "יצחק", "אמר"]) else
  false

theorem raisedOrCovered (exposed : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (context53bp23.drop 23).take 4 = ["שאוחזין", "האליה", "שלהן", "למעלה"] ∧
     (words.drop 0).take 7 = ["מאי", "משמע", "דהאי", "שחוזות", "לישנא", "דגלויי", "הוא"]) ∧
    ((false != exposed) = true ↔ exposed = true) := by
  refine ⟨by decide, ?_⟩
  cases exposed <;> decide

theorem threeConsonants :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (context54ap1.drop 0).take 4 = ["שית", "זונה", "ונצורת", "לב:"] ∧
     (words.drop 3).take 1 = ["שחוזות"] ∧
     (words.drop 7).take 7 = ["דכתיב", "(משלי", "ז,", "י)", "והנה", "אשה", "לקראתו"]) ∧
    (((frame "שית זונה").take 3).map exchange = (frame "שחוזות").take 3 ∧ (frame "שית זונה").take 3 ≠ (frame "שחוזות").take 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheWordForTheExposedTail
