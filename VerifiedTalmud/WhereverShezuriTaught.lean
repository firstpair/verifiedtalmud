import VerifiedTalmud.Catalog
/-! 31b:1. The argument concerns Rabbi Shimon Shezuri’s teachings. The rejected restriction would drop teachings found only in a baraita. Rabbi Ḥanina’s reported formulation covers either setting. -/
namespace Talmud.WhereverShezuriTaught
open Catalog

def words : List String := ["מי", "קאמר", "במשנתינו", "כל", "מקום", "ששנה", "קאמר"]

abbrev narrow709 (taught mishna : Bool) := taught && mishna
abbrev scope709 (taught mishna baraita : Bool) := taught && (mishna || baraita)

theorem textualCase (t m b : Bool) :
    ((words.drop 0).take 3 = ["מי", "קאמר", "במשנתינו"]) ∧
    (narrow709 t m ≠ scope709 t m b ↔ t = true ∧ m = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases m <;> cases b <;> decide

theorem consequence (t : Bool) :
    ((words.drop 3).take 4 = ["כל", "מקום", "ששנה", "קאמר"]) ∧
    (scope709 t true false = scope709 t false true ∧ scope709 t false true = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WhereverShezuriTaught
