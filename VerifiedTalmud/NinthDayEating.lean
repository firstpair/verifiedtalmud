import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 81b:4. The verse mentions the ninth, and the fast falls on the tenth. A true flag means the person eats and drinks on the ninth and fasts on the tenth. -/
namespace Talmud.NinthDayEating
open Catalog

def words : List String := ["ותנא", "דעצם", "עצם", "האי", "בתשעה", "לחודש", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לכדתני", "חייא", "בר", "רב", "מדיפתי", "דתני", "חייא", "בר", "רב", "מדיפתי", "ועניתם", "את", "נפשותיכם", "בתשעה", "וכי", "בתשעה", "מתענין", "והלא", "בעשור", "מתענין", "אלא", "לומר", "לך", "כל", "האוכל", "ושותה", "בתשיעי", "מעלה", "עליו", "הכתוב", "כאילו", "התענה", "תשיעי", "ועשירי"]

abbrev credited (eatsNinth : Bool) : Nat := if eatsNinth then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «hiyya-b-rav-of-difti» then decide ((words.drop 12).take 4 = ["חייא", "בר", "רב", "מדיפתי"]) else
  false

theorem textualCase (verse fast : Nat) :
    (inPassage «hiyya-b-rav-of-difti» = true ∧
     (words.drop 25).take 6 = ["וכי", "בתשעה", "מתענין", "והלא", "בעשור", "מתענין"]) ∧
    (verse = 9 → fast = 10 → fast = verse + 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e : Bool) :
    (inPassage «hiyya-b-rav-of-difti» = true ∧
     (words.drop 41).take 4 = ["כאילו", "התענה", "תשיעי", "ועשירי"]) ∧
    (credited e = 2 ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.NinthDayEating
