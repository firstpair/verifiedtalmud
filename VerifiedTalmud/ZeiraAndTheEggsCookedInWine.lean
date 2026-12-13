import VerifiedTalmud.Catalog
/-! 6a:12. In the pair who were served eggs, different eating decisions identify different guests, with Rabbi Zeira the one who refrained. Of the two guests the one who raised the concern about demai and the one who ate must be distinct. The reply reports an oversight. -/
namespace Talmud.ZeiraAndTheEggsCookedInWine
open Catalog

def words : List String := ["רבי", "זירא", "ורב", "אסי", "איקלעו", "לפונדקא", "דיאי", "אייתו", "לקמייהו", "ביצים", "המצומקות", "ביין", "רבי", "זירא", "לא", "אכל", "ורב", "אסי", "אכל", "א\"ל", "רבי", "זירא", "לרב", "אסי", "ולא", "חייש", "מר", "לתערובת", "דמאי", "א\"ל", "לאו", "אדעתאי"]

def ate (zeira : Bool) := !zeira
def raised (zeira : Bool) := zeira

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 12).take 7 = ["רבי", "זירא", "לא", "אכל", "ורב", "אסי", "אכל"]) ∧
    (ate a ≠ ate b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 24).take 5 = ["ולא", "חייש", "מר", "לתערובת", "דמאי"] ∧
     (words.drop 30).take 2 = ["לאו", "אדעתאי"]) ∧
    (raised a = true → ate b = true → a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ZeiraAndTheEggsCookedInWine
