import VerifiedTalmud.Catalog
/-! 92a:3. Rava reports Rav Sheshet’s identification of the provider in Proverbs with Joseph in Genesis. -/
namespace Talmud.GiftOfLearning
open Catalog

def words : List String := ["ואם", "למדו", "מה", "שכרו", "אמר", "רבא", "אמר", "רב", "ששת", "זוכה", "לברכות", "כיוסף", "שנאמר", "(משלי", "יא,", "כו)", "וברכה", "לראש", "משביר", "ואין", "משביר", "אלא", "יוסף", "שנאמר", "(בראשית", "מב,", "ו)", "ויוסף", "הוא", "[השליט", "על", "הארץ", "הוא]", "המשביר", "לכל", "עם", "הארץ"]

def named (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 2 = ["אמר", "רבא"]) else
  if p = «rav-sheshet» then decide ((words.drop 6).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «joseph» then decide ((words.drop 11).take 1 = ["כיוסף"]) else
  false
def definite (w : String) := "ה" ++ w

theorem identification :
    named «rava» = true ∧
    named «rav-sheshet» = true ∧
    named «joseph» = true ∧
    (words.drop 16).take 3 = ["וברכה", "לראש", "משביר"] ∧
    (words.drop 19).take 4 = ["ואין", "משביר", "אלא", "יוסף"] ∧
    (words.drop 27).take 2 = ["ויוסף", "הוא"] ∧
    (definite (words[18]!) = words[33]!) := by
  decide

theorem promise :
    named «rava» = true ∧
    named «rav-sheshet» = true ∧
    named «joseph» = true ∧
    (words.drop 0).take 4 = ["ואם", "למדו", "מה", "שכרו"] ∧
    (words.drop 9).take 3 = ["זוכה", "לברכות", "כיוסף"] ∧
    (words.drop 33).take 4 = ["המשביר", "לכל", "עם", "הארץ"] ∧
    (definite "משביר" = words[33]!) := by
  decide

end Talmud.GiftOfLearning
