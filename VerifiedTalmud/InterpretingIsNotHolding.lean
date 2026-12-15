import VerifiedTalmud.Catalog
/-! 28b:12. Since he explained the mishna according to Rabbi Yehuda, he holds like him; the flags mark the explanation and a contrary statement. Rav Adda bar Ahava is left unnamed because the catalog’s two entries for him cannot yet be told apart. The Gemara objects with another statement of his to the contrary, which would defeat it. -/
namespace Talmud.InterpretingIsNotHolding
open Catalog

def words : List String := ["ומדקא", "מתרץ", "רב", "אדא", "בר", "אהבה", "אליבא", "דר'", "יהודה", "ש\"מ", "כר\"י", "ס\"ל", "ומי", "א\"ר", "אדא", "בר", "אהבה", "הכי", "והא\"ר", "אדא", "בר", "אהבה"]

abbrev holds (interpretedFor contrary : Bool) : Bool := interpretedFor && !contrary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 3 = ["אליבא", "דר'", "יהודה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 2 = ["ומדקא", "מתרץ"]) ∧
    (holds true false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 6 = ["ומי", "א\"ר", "אדא", "בר", "אהבה", "הכי"]) ∧
    (holds i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.InterpretingIsNotHolding
