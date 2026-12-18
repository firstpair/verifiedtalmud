import VerifiedTalmud.Catalog
/-! 80b:12. Rabbi Zeira’s explanation continues at 81a:1. The positive formulation permits from day eight onward. Count birth as day one and consider only this age condition. The continuation distinguishes a limit inferred from a positive commandment. The model locates its boundary and makes no separate claim about penalties. -/
namespace Talmud.ZeiraAndTheEighthDayBoundary
open Catalog

def words : List String := ["רבי", "זירא", "אמר", "הנח", "למחוסר", "זמן", "דהכתוב"]

abbrev timely1444 (day : Nat) := 8 ≤ day

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase (d n : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 0).take 7 = ["רבי", "זירא", "אמר", "הנח", "למחוסר", "זמן", "דהכתוב"]) ∧
    (1 ≤ d → (timely1444 (d+n) ↔ 8-d ≤ n)) := by
  refine ⟨by decide, ?_⟩
  unfold timely1444
  omega

theorem consequence (d : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 3).take 4 = ["הנח", "למחוסר", "זמן", "דהכתוב"]) ∧
    ((¬ timely1444 d ∧ timely1444 (d+1)) ↔ d = 7) := by
  refine ⟨by decide, ?_⟩
  unfold timely1444
  omega

end Talmud.ZeiraAndTheEighthDayBoundary
