import VerifiedTalmud.Catalog
/-! 65a:4–6. The first flag marks a labor prohibited by Torah law, the second an act done in the Temple, where rabbinic decrees do not apply. The first flag adopts Rabbi Eliezer’s view that sweeping is a Torah labor; the second marks an unwitting act. The Rabbis hold it is only a rabbinic prohibition. -/
namespace Talmud.SweepingInTheTemple
open Catalog

def paragraph4 : List String := ["כמעשהו", "בחול", "וכו':", "שלא", "ברצון", "מאן", "אמר", "רב", "חסדא", "שלא", "ברצון", "רבי", "אליעזר", "דאי", "רבנן", "הא", "אמרי", "שבות", "הוא", "ואין", "שבות", "במקדש"]
def paragraph5 : List String := ["מאי", "היא", "דתניא", "אחד", "החולב", "והמחבץ", "והמגבן", "כגרוגרות", "המכבד", "והמרבץ", "והרודה", "חלות", "דבש", "בשוגג", "בשבת", "חייב", "חטאת", "הזיד", "ביום", "טוב", "לוקה", "את", "הארבעים", "דברי", "רבי", "אליעזר"]
def paragraph6 : List String := ["וחכמים", "אומרים", "אחד", "זה", "ואחד", "זה", "אינו", "אלא", "משום", "שבות"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev permittedInTemple (torahLabor inTemple : Bool) := inTemple && !torahLabor
abbrev sinOffering (eliezerView unwitting : Bool) := eliezerView && unwitting

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 6).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 45).take 3 = ["דברי", "רבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 19).take 3 = ["ואין", "שבות", "במקדש"]) ∧
    (permittedInTemple false true = true ∧ permittedInTemple true true = false ∧ permittedInTemple false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 50).take 8 = ["אחד", "זה", "ואחד", "זה", "אינו", "אלא", "משום", "שבות"]) ∧
    (sinOffering false u = false ∧ (sinOffering true u = true ↔ u = true)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.SweepingInTheTemple
