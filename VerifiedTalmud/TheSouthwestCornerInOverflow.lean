import VerifiedTalmud.Catalog
/-! 64a:4. The list represents uses of the upper southwest corner. Bird offerings move there when the east is crowded. Yoḥanan explains the ordinary eastern preference by proximity to the ash deposit. Removing the bird case leaves both libations in either situation. -/
namespace Talmud.TheSouthwestCornerInOverflow
open Catalog

def words : List String := ["מלמעלה", "ניסוך", "המים", "והיין", "ועולת", "העוף", "כשהיא", "רבה", "במזרח:", "מ\"ט", "רבי", "יוחנן", "אמר", "מפני", "שקרובה", "מבית", "הדשן"]

inductive Service where | water | wine | bird deriving DecidableEq
abbrev southwest (crowded : Bool) : List Service := [.water,.wine] ++ if crowded then [.bird] else []

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 3 = ["ניסוך", "המים", "והיין"] ∧
     (words.drop 4).take 5 = ["ועולת", "העוף", "כשהיא", "רבה", "במזרח:"]) ∧
    (Service.bird ∈ southwest c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 4 = ["מפני", "שקרובה", "מבית", "הדשן"]) ∧
    ((southwest c).erase .bird = [.water,.wine]) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheSouthwestCornerInOverflow
