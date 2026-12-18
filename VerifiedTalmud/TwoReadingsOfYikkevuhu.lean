import VerifiedTalmud.Catalog
/-! 92a:1–2. Keep the withholding of Torah fixed. The first exposition reads a curse, while Ulla bar Yishmael takes the disputed verb as an image of perforation. The bored opening in Kings supplies the verbal parallel. The sieve and the launderer’s sprinkler are distinct images with the same feature. -/
namespace Talmud.TwoReadingsOfYikkevuhu
open Catalog

def paragraph1 : List String := ["יקבוהו", "לאום", "ואין", "לאום", "אלא", "עוברין", "שנאמר", "(בראשית", "כה,", "כג)", "ולאום", "מלאום", "יאמץ", "ואין", "קבה", "אלא", "קללה", "שנאמר", "(במדבר", "כג,", "ח)", "מה", "אקב", "לא", "קבה", "אל", "ואין", "בר", "אלא", "תורה", "שנאמר", "(תהלים", "ב,", "יב)", "נשקו", "בר", "פן", "יאנף"]
def paragraph2 : List String := ["עולא", "בר", "ישמעאל", "אומר", "מנקבין", "אותו", "ככברה", "כתיב", "הכא", "(משלי", "יא,", "כו)", "יקבוהו", "לאום", "וכתיב", "התם", "(מלכים", "ב", "יב,", "י)", "ויקב", "חור", "בדלתו", "ואמר", "אביי", "כי", "אוכלא", "דקצרי"]

def words : List String := paragraph1 ++ paragraph2
inductive Reading1309 where
  | curse | sieve | sprinkler
  deriving DecidableEq
open Reading1309
abbrev perforation1309 (r : Reading1309) := r ≠ curse

def inPassage (p : Person) : Bool :=
  if p = «ulla-bar-yishmael» then decide ((words.drop 38).take 3 = ["עולא", "בר", "ישמעאל"]) else
  if p = «abaye» then decide ((words.drop 62).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «ulla-bar-yishmael» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 4 = ["ואין", "קבה", "אלא", "קללה"] ∧
     (words.drop 38).take 7 = ["עולא", "בר", "ישמעאל", "אומר", "מנקבין", "אותו", "ככברה"]) ∧
    (¬ perforation1309 curse ∧ perforation1309 sieve) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla-bar-yishmael» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 58).take 3 = ["ויקב", "חור", "בדלתו"] ∧
     (words.drop 61).take 5 = ["ואמר", "אביי", "כי", "אוכלא", "דקצרי"]) ∧
    (sieve ≠ sprinkler ∧ (perforation1309 sieve ↔ perforation1309 sprinkler)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReadingsOfYikkevuhu
