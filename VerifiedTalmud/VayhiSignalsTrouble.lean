import VerifiedTalmud.Catalog
/-! 10b:6. The list runs from Babel to Hannah. Even this favourable “vayhi” is followed by trouble. -/
namespace Talmud.VayhiSignalsTrouble
open Catalog

def words : List String := ["ויהי", "בנסעם", "מקדם", "(בראשית", "יא,", "ב)", "הבה", "נבנה", "לנו", "עיר", "(בראשית", "יא,", "ד)", "ויהי", "בימי", "אמרפל", "(בראשית", "יד,", "א)", "עשו", "מלחמה", "(בראשית", "יד,", "ב)", "ויהי", "בהיות", "יהושע", "ביריחו", "(יהושע", "ה,", "יג)", "וחרבו", "שלופה", "בידו", "ויהי", "ה'", "את", "יהושע", "(יהושע", "ו,", "כז)", "וימעלו", "בני", "ישראל", "(יהושע", "ז,", "א)", "ויהי", "איש", "אחד", "מן", "הרמתים", "(שמואל", "א", "א,", "א)", "כי", "את", "חנה", "אהב", "וה'", "סגר", "רחמה", "(שמואל", "א", "א,", "ה)"]

abbrev troubles2352 : List String := ["Babel","Amraphel’s war","Joshua’s drawn sword","Israel’s trespass","Hannah’s closed womb"]

def inPassage (p : Person) : Bool :=
  if p = «amraphel» then decide ((words.drop 14).take 2 = ["בימי", "אמרפל"]) else
  if p = «joshua» then decide ((words.drop 26).take 2 = ["יהושע", "ביריחו"]) else
  if p = «hannah» then decide ((words.drop 56).take 3 = ["כי", "את", "חנה"]) else
  false

theorem textualCase  :
    (inPassage «amraphel» = true ∧
     inPassage «joshua» = true ∧
     inPassage «hannah» = true ∧
     (words.drop 0).take 3 = ["ויהי", "בנסעם", "מקדם"]) ∧
    (troubles2352.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «amraphel» = true ∧
     inPassage «joshua» = true ∧
     inPassage «hannah» = true ∧
     (words.drop 34).take 10 = ["ויהי", "ה'", "את", "יהושע", "(יהושע", "ו,", "כז)", "וימעלו", "בני", "ישראל"]) ∧
    (troubles2352.contains "Israel’s trespass" = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VayhiSignalsTrouble
