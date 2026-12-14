import VerifiedTalmud.Catalog
/-! 54b:24–26. The word “ox” is needed to teach muzzling by verbal analogy. “Donkey” teaches unloading and “your cattle” diverse kinds, each by verbal analogy. -/
namespace Talmud.OxDonkeyAndYourCattleEachTeach
open Catalog

def paragraph24 : List String := ["אמרי", "שור", "לאגמורי", "שור", "שור", "לחסימה"]
def paragraph25 : List String := ["חמור", "לאגמורי", "חמור", "חמור", "לפריקה"]
def paragraph26 : List String := ["בהמתך", "לאגמורי", "בהמתך", "בהמתך", "לכלאים"]

def words : List String := paragraph24 ++ paragraph25 ++ paragraph26
abbrev teaches (word : String) : String := if word = "ox" then "muzzling" else if word = "donkey" then "unloading" else if word = "your cattle" then "diverse kinds" else "none"

theorem textualCase  :
    ((words.drop 1).take 5 = ["שור", "לאגמורי", "שור", "שור", "לחסימה"]) ∧
    (teaches "ox" = "muzzling") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["בהמתך", "לאגמורי", "בהמתך", "בהמתך", "לכלאים"]) ∧
    (teaches "donkey" = "unloading" ∧ teaches "your cattle" = "diverse kinds") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OxDonkeyAndYourCattleEachTeach
