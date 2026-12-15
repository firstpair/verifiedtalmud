import VerifiedTalmud.Catalog
/-! 57b:12. Each flag records whether the robber was armed, first as alleged and then as found. The finding must contradict an armed claim in one particular direction. -/
namespace Talmud.ZeirasClaimAndTheActualRobber
open Catalog

def words : List String := ["רבי", "זירא", "אמר", "הכא", "במאי", "עסקינן", "בטוען", "טענת", "לסטים", "מזויין", "ונמצא", "לסטים", "שאינו", "מזויין:"]

abbrev described (claimed actual : Bool) := claimed && !actual

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 0).take 10 = ["רבי", "זירא", "אמר", "הכא", "במאי", "עסקינן", "בטוען", "טענת", "לסטים", "מזויין"]) ∧
    (described a a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 10).take 4 = ["ונמצא", "לסטים", "שאינו", "מזויין:"]) ∧
    (described a (!a) = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ZeirasClaimAndTheActualRobber
