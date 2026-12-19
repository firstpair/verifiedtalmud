import VerifiedTalmud.Catalog
/-! 67a:13–14. With a retraction, observation and hearing alone do not lead to referral in this account. Assume the only replies are retraction and renewed insistence. The bracketed addition identifies Ben Stada at Lod as an instance of the procedure. -/
namespace Talmud.WitnessesAndRetractionAtLod
open Catalog

def paragraph13 : List String := ["כיצד", "עושין", "לו", "מדליקין", "לו", "את", "הנר", "בבית", "הפנימי", "ומושיבין", "לו", "עדים", "בבית", "החיצון", "כדי", "שיהו", "הן", "רואין", "אותו", "ושומעין", "את", "קולו", "והוא", "אינו", "רואה", "אותן", "והלה", "אומר", "לו", "אמור", "מה", "שאמרת", "לי", "ביחוד", "והוא", "אומר", "לו", "והלה", "אומר", "לו", "היאך", "נניח", "את", "אלהינו", "שבשמים", "ונעבוד", "עבודת", "כוכבים", "אם", "חוזר", "בו", "מוטב", "ואם", "אמר", "כך", "היא", "חובתנו", "וכך", "יפה", "לנו", "העדים", "ששומעין", "מבחוץ", "מביאין", "אותו", "לבית", "דין", "וסוקלין", "אותו:"]
def paragraph14 : List String := ["[הוספה", "מחסרונות", "הש\"ס:", "וכן", "עשו", "לבן", "סטדא", "בלוד", "ותלאוהו", "בערב", "הפסח"]

def words : List String := paragraph13 ++ paragraph14
def referred (observed heard retracted : Bool) :=
  observed && heard && !retracted

def inPassage (p : Person) : Bool :=
  if p = «ben-stada» then decide ((words.drop 74).take 3 = ["לבן", "סטדא", "בלוד"]) else
  false

theorem textualCase (seen heard : Bool) :
    (inPassage «ben-stada» = true ∧
     (words.drop 14).take 8 = ["כדי", "שיהו", "הן", "רואין", "אותו", "ושומעין", "את", "קולו"] ∧
     (words.drop 48).take 4 = ["אם", "חוזר", "בו", "מוטב"]) ∧
    (referred seen heard true = false) := by
  refine ⟨by decide, ?_⟩
  cases seen <;> cases heard <;> decide

theorem consequence (r : Bool) :
    (inPassage «ben-stada» = true ∧
     (words.drop 60).take 7 = ["העדים", "ששומעין", "מבחוץ", "מביאין", "אותו", "לבית", "דין"] ∧
     (words.drop 72).take 5 = ["וכן", "עשו", "לבן", "סטדא", "בלוד"]) ∧
    (referred true true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WitnessesAndRetractionAtLod
