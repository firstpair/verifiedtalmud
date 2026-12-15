import VerifiedTalmud.Catalog
/-! 59a:19. The opening names Yosei. His figures appear on Zevachim 59b:1–2. Assume positive areas and count each animal once using the two totals on 59b. Compare by cross multiplication without inferring physical capacity or equal processing times. -/
namespace Talmud.YoseisReplyOnTheTwoAltars
open Catalog

def words : List String := ["א\"ל", "רבי", "יוסי"]

abbrev speaker := «rabbi-yose-b-chalafta»
abbrev denser (early later : Nat) := 1000 * later > (22000 + 120000) * early

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 3 = ["א\"ל", "רבי", "יוסי"]) ∧
    (speaker = «rabbi-yose-b-chalafta» ∧ words.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 3 = ["א\"ל", "רבי", "יוסי"]) ∧
    (denser a b ↔ 142 * a < b) := by
  refine ⟨by decide, ?_⟩
  unfold denser
  omega

end Talmud.YoseisReplyOnTheTwoAltars
