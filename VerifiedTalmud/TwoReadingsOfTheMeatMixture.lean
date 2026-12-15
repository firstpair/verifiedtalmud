import VerifiedTalmud.Catalog
/-! 23a:18–19. For a minority component outside the altar case, the distinction stated here gives no protection based on sameness. Use Menachot 23b:1 for the appearance test and restrict to the ordinary mixture. The question continues across the page. -/
namespace Talmud.TwoReadingsOfTheMeatMixture
open Catalog

def paragraph18 : List String := ["אליבא", "דמאן", "אי", "אליבא", "דרבנן", "הא", "אמרי", "עולין", "הוא", "דלא", "מבטלי", "אהדדי", "אבל", "מין", "במינו", "בטל"]
def paragraph19 : List String := ["אי", "אליבא", "דרבי", "יהודה", "והא"]

def words : List String := paragraph18 ++ paragraph19
abbrev protectedFromNullification (yehuda ascending same : Bool) := if yehuda then same else ascending

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 2 = ["דרבי", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 9 = ["עולין", "הוא", "דלא", "מבטלי", "אהדדי", "אבל", "מין", "במינו", "בטל"]) ∧
    (protectedFromNullification false false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 5 = ["אי", "אליבא", "דרבי", "יהודה", "והא"]) ∧
    (protectedFromNullification true false s ≠ protectedFromNullification false false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoReadingsOfTheMeatMixture
