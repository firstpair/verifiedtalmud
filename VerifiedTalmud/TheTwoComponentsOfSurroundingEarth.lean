import VerifiedTalmud.Catalog
/-! 65a:8. Elazar son of Tzadok lists wood chips and clods of earth. This passage does not distinguish the two catalog entries for that name. Removing the wood chips leaves only one of the two categories. No numerical depth is supplied in this paragraph. -/
namespace Talmud.TheTwoComponentsOfSurroundingEarth
open Catalog

def words : List String := ["מיתיבי", "וכמה", "שיעור", "תפוסה", "פירש", "רבי", "אלעזר", "ברבי", "צדוק", "נוטל", "את", "הקיסמין", "ואת", "הקססות"]

inductive Material where | chips | clods deriving DecidableEq
abbrev taken := [Material.chips,.clods]

theorem textualCase  :
    ((words.drop 9).take 5 = ["נוטל", "את", "הקיסמין", "ואת", "הקססות"]) ∧
    (taken.Nodup ∧ taken.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["וכמה", "שיעור", "תפוסה"] ∧
     (words.drop 10).take 4 = ["את", "הקיסמין", "ואת", "הקססות"]) ∧
    (taken.erase .chips = [.clods] ∧ taken.erase .chips ≠ taken) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoComponentsOfSurroundingEarth
