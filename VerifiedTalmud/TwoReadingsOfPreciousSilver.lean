import VerifiedTalmud.Catalog
import VerifiedTalmud.DoubleLivelihood
/-! 63a:21. Rabbi Shmuel bar Naḥmani describes how sustenance reaches the recipient. Compare the separate doubling interpretation of 63a:20. A constant positive amount illustrates the distinction. Read the bird image as a manner of arrival, leaving quantity free. For any initial amount, doubling is compatible with that image. -/
namespace Talmud.TwoReadingsOfPreciousSilver
open Catalog

def words : List String := ["ר'", "שמואל", "בר", "נחמני", "אמר", "פרנסתו", "מעופפת", "לו", "כצפור", "שנאמר", "וכסף", "תועפות", "לך"]

abbrev doubled1320 := Talmud.DoubleLivelihood.promise «rabbi-elazar-hakappar»
abbrev arrives1320 (flies : Bool) (_amount : Nat) := flies = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 1).take 3 = ["שמואל", "בר", "נחמני"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 5).take 4 = ["פרנסתו", "מעופפת", "לו", "כצפור"]) ∧
    (arrives1320 true 1 ∧ ¬ doubled1320 1 1) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl, fun h => by have := h.2; omega⟩

theorem consequence (a : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 10).take 3 = ["וכסף", "תועפות", "לך"]) ∧
    (arrives1320 true (a+a) ∧ doubled1320 a (a+a)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,rfl,rfl⟩

end Talmud.TwoReadingsOfPreciousSilver
