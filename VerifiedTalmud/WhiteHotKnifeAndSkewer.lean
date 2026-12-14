import VerifiedTalmud.Catalog
/-! 8a:8–9. The first flag marks a white-hot knife; the second marks the cut taking effect before the heat. Rabbi Zeira reports it. The first flag marks the blow taking effect first; the second marks the heat. The later effect decides, so the mark is a burn. The Gemara answers that stabbing with a skewer is like cutting. -/
namespace Talmud.WhiteHotKnifeAndSkewer
open Catalog

def paragraph8 : List String := ["ת\"ש", "דאמר", "ר'", "זירא", "אמר", "שמואל", "ליבן", "סכין", "ושחט", "בה", "שחיטתו", "כשירה", "חידודה", "קודם", "לליבונה", "אלמא", "חבטא", "קדים", "חדוד", "שאני"]
def paragraph9 : List String := ["ת\"ש", "ליבן", "שפוד", "והכה", "בו", "נדון", "משום", "מכות", "אש", "אלמא", "חבטא", "קדים", "התם", "נמי", "דברזייה", "מיברז", "דהיינו", "חדוד:"]

def words : List String := paragraph8 ++ paragraph9
abbrev slaughterValid (whiteHot cutFirst : Bool) : Bool := !whiteHot || cutFirst
abbrev markIsBurn (blowFirst heated : Bool) : Bool := heated && blowFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 3).take 1 = ["זירא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["שמואל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 9 = ["ליבן", "סכין", "ושחט", "בה", "שחיטתו", "כשירה", "חידודה", "קודם", "לליבונה"]) ∧
    (slaughterValid true true = true ∧ slaughterValid false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 21).take 8 = ["ליבן", "שפוד", "והכה", "בו", "נדון", "משום", "מכות", "אש"]) ∧
    (markIsBurn true h = h ∧ markIsBurn false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WhiteHotKnifeAndSkewer
