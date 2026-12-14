import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 64b:15–16. The verse lists ox, donkey and sheep. With “if the theft be found” used for Rava bar Ahilai’s teaching, none of the three details has been explained yet. A passage is repeated only for something new it adds, so a repetition with nothing new is not allowed. -/
namespace Talmud.WhyAllTheDetailsOfTheft
open Catalog

def paragraph15 : List String := ["ולמ\"ד", "חד", "בגנב", "וחד", "בטוען", "טענת", "גנב", "דנפקא", "ליה", "גנב", "מהתם", "בשלמא", "אם", "המצא", "תמצא", "לכדרבא", "בר", "אהילאי", "אבל", "כל", "הני", "פרטי", "למה", "לי"]
def paragraph16 : List String := ["כדתנא", "דבי", "רבי", "ישמעאל", "דתנא", "דבי", "רבי", "ישמעאל", "כל", "פרשה", "שנאמרה", "ונשנית", "לא", "נשנית", "אלא", "לדבר", "שנתחדש", "בה"]

def words : List String := paragraph15 ++ paragraph16
abbrev unexplained (details explained : Nat) : Nat := details - explained
abbrev repetitionAllowed (repeated novel : Bool) : Bool := !repeated || novel

def inPassage (p : Person) : Bool :=
  if p = «rava-b-ahilai» then decide ((words.drop 15).take 3 = ["לכדרבא", "בר", "אהילאי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 28).take 4 = ["דתנא", "דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rava-b-ahilai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 18).take 6 = ["אבל", "כל", "הני", "פרטי", "למה", "לי"]) ∧
    (unexplained 3 0 = 3 ∧ unexplained 3 3 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava-b-ahilai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 32).take 10 = ["כל", "פרשה", "שנאמרה", "ונשנית", "לא", "נשנית", "אלא", "לדבר", "שנתחדש", "בה"]) ∧
    (repetitionAllowed true false = false ∧ repetitionAllowed true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyAllTheDetailsOfTheft
