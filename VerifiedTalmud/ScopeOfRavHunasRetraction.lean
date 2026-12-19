import VerifiedTalmud.Catalog
/-! 4a:2, 4a:3. Rav Pappa speculates that Rav Huna would have changed his view. Both readings include tearing a garment. Whether the other cases would also change remains unresolved. Take the inclusion according to Abaye’s subsequent answer. A child old enough for training is included under the rabbinic rule, with the verse as support. -/
namespace Talmud.ScopeOfRavHunasRetraction
open Catalog

def paragraph2 : List String := ["איבעיא", "להו", "כי", "הוה", "הדר", "ביה", "ממקרע", "כסותו", "הוא", "דהוה", "הדר", "ביה", "דדמיא", "להא", "או", "דלמא", "מכולהו", "הוה", "הדר", "תיקו:"]
def paragraph3 : List String := ["וטומטום", "ואנדרוגינוס", "כו':", "תנו", "רבנן", "זכור", "להוציא", "את", "הנשים", "זכורך", "להוציא", "טומטום", "ואנדרוגינוס", "כל", "זכורך", "לרבות", "את", "הקטנים"]

def words : List String := paragraph2 ++ paragraph3
def context4ap1 : List String := ["כמי", "שנגח", "שור", "חמור", "וגמל", "ונעשה", "מועד", "לכל", "אמר", "רב", "פפא", "אי", "שמיע", "ליה", "לרב", "הונא", "הא", "דתניא", "אי", "זהו", "שוטה", "זה", "המאבד", "כל", "מה", "שנותנים", "לו", "הוה", "הדר", "ביה"]
def context4ap8 : List String := ["אמר", "מר", "כל", "זכורך", "לרבות", "את", "הקטנים", "והתנן", "חוץ", "מחרש", "שוטה", "וקטן", "אמר", "אביי", "לא", "קשיא", "כאן", "בקטן", "שהגיע", "לחינוך", "כאן", "בקטן", "שלא", "הגיע", "לחינוך", "קטן", "שהגיע", "לחינוך", "דרבנן", "היא", "אין", "ה\"נ", "וקרא", "אסמכתא", "בעלמא"]
def retract (allCases tearing : Bool) := allCases || tearing
def child (trained rabbinic : Bool) := trained && rabbinic
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context4ap1.drop 8).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rav-huna» then decide ((context4ap1.drop 14).take 2 = ["לרב", "הונא"]) else
  if p = «abaye» then decide ((context4ap8.drop 12).take 2 = ["אמר", "אביי"]) else
  false

theorem undecided (allCases : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 14).take 6 = ["או", "דלמא", "מכולהו", "הוה", "הדר", "תיקו:"]) ∧
    (retract allCases true = true ∧ retract allCases false = allCases) := by
  refine ⟨by decide, ?_⟩
  cases allCases <;> decide

theorem training (trained : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 33).take 5 = ["כל", "זכורך", "לרבות", "את", "הקטנים"]) ∧
    (((context4ap8.drop 25).take 5 = ["קטן", "שהגיע", "לחינוך", "דרבנן", "היא"]) ∧ (child trained false = false ∧ child trained true = trained)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases trained <;> decide

end Talmud.ScopeOfRavHunasRetraction
