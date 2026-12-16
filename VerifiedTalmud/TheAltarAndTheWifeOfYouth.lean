import VerifiedTalmud.Catalog
/-! 22a:16. The altar occurs twice. The plural tears in the teaching correspond to the singular tear in the citation. The second Malachi citation identifies the wife of youth as companion and covenant partner. Both citations belong to chapter two. -/
namespace Talmud.TheAltarAndTheWifeOfYouth
open Catalog

def words : List String := ["א\"ר", "אליעזר", "כל", "המגרש", "את", "אשתו", "ראשונה", "אפילו", "מזבח", "מוריד", "עליו", "דמעות", "שנאמר", "(מלאכי", "ב,", "יג)", "וזאת", "שנית", "תעשו", "כסות", "דמעה", "את", "מזבח", "ה'", "בכי", "ואנקה", "מאין", "עוד", "פנות", "אל", "המנחה", "ולקחת", "רצון", "מידכם", "וכתיב", "(מלאכי", "ב,", "יד)", "ואמרתם", "על", "מה", "על", "כי", "ה'", "העיד", "בינך", "ובין", "אשת", "נעוריך", "אשר", "אתה", "בגדתה", "בה", "והיא", "חברתך", "ואשת", "בריתך"]

abbrev tally156 (w : String) := (words.filter (· == w)).length

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 1 = ["אליעזר"]) else
  if p = «malachi» then decide ((words.drop 13).take 1 = ["(מלאכי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «malachi» = true ∧
     (words.drop 0).take 12 = ["א\"ר", "אליעזר", "כל", "המגרש", "את", "אשתו", "ראשונה", "אפילו", "מזבח", "מוריד", "עליו", "דמעות"] ∧
     (words.drop 19).take 4 = ["כסות", "דמעה", "את", "מזבח"]) ∧
    (tally156 "מזבח" = 2 ∧ tally156 "דמעות" = 1 ∧ tally156 "דמעה" = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «malachi» = true ∧
     (words.drop 34).take 4 = ["וכתיב", "(מלאכי", "ב,", "יד)"] ∧
     (words.drop 47).take 2 = ["אשת", "נעוריך"] ∧
     (words.drop 53).take 4 = ["והיא", "חברתך", "ואשת", "בריתך"]) ∧
    (tally156 "(מלאכי" = 2 ∧ tally156 "ב," = 2 ∧ words.drop (words.length - 4) = ["והיא","חברתך","ואשת","בריתך"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheAltarAndTheWifeOfYouth
