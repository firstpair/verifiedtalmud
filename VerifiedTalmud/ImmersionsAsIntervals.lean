import VerifiedTalmud.Catalog
/-! 17a:17. Count three acts in sequence with one immersion between each consecutive pair. Each immersion plays the role of the days between Sabbaths. With one interval between consecutive acts, the count of acts exceeds the intervals by one. -/
namespace Talmud.ImmersionsAsIntervals
open Catalog

def words : List String := ["אמר", "רבא", "כגון", "שבא", "עליה", "וטבלה", "וראתה", "וחזר", "ובא", "עליה", "וטבלה", "וחזר", "ובא", "עליה", "דטבילות", "הויין", "כימים", "שבינתים"]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (acts gaps : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 11 = ["שבא", "עליה", "וטבלה", "וראתה", "וחזר", "ובא", "עליה", "וטבלה", "וחזר", "ובא", "עליה"]) ∧
    (acts = 3 → gaps = acts - 1 → gaps = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (acts gaps : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 4 = ["דטבילות", "הויין", "כימים", "שבינתים"]) ∧
    (acts = gaps + 1 → gaps = 2 → acts = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ImmersionsAsIntervals
