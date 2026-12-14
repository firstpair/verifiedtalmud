import VerifiedTalmud.Catalog
/-! 7b:11. Measure a square of four cubits by four cubits in square cubits. Use whole cubits for the comparison. -/
namespace Talmud.FourCubitSukkah
open Catalog

def words : List String := ["רבי", "דתניא", "רבי", "אומר", "כל", "סוכה", "שאין", "בה", "ארבע", "אמות", "על", "ד'", "אמות", "פסולה"]

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 3 = ["דתניא", "רבי", "אומר"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 4).take 7 = ["כל", "סוכה", "שאין", "בה", "ארבע", "אמות", "על"]) ∧
    (w = 4 → 4*w = 16) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 13).take 1 = ["פסולה"]) ∧
    (a < 4 → a + 1 ≤ 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourCubitSukkah
