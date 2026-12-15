import VerifiedTalmud.Catalog
/-! 10b:3. Compare the instruction with the account of gold covered with wheat at the sack openings. Use Rabbi’s stated lack of present need and the reply about successors. No specific amount or actual distribution is asserted. -/
namespace Talmud.TheWheatAndGoldSentToRabbi
open Catalog

def words : List String := ["כל", "יומא", "הוה", "שדר", "ליה", "דהבא", "פריכא", "במטראתא", "וחיטי", "אפומייהו", "אמר", "להו", "אמטיו", "חיטי", "לרבי", "אמר", "[ליה", "רבי]", "לא", "צריכנא", "אית", "לי", "טובא", "אמר", "ליהוו", "למאן", "דבתרך", "דיהבי", "לבתראי", "דאתו", "בתרך", "ודאתי", "מינייהו", "ניפוק", "עלייהו"]

abbrev balance (received used reserved : Nat) := received - used - reserved

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 14).take 1 = ["לרבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 5).take 5 = ["דהבא", "פריכא", "במטראתא", "וחיטי", "אפומייהו"] ∧
     (words.drop 12).take 3 = ["אמטיו", "חיטי", "לרבי"]) ∧
    ((words.drop 12).take 3 = ["אמטיו","חיטי","לרבי"] ∧ "דהבא" ∈ words.take 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 18).take 5 = ["לא", "צריכנא", "אית", "לי", "טובא"] ∧
     (words.drop 24).take 3 = ["ליהוו", "למאן", "דבתרך"]) ∧
    (balance n 0 n = 0) := by
  refine ⟨by decide, ?_⟩
  unfold balance; omega

end Talmud.TheWheatAndGoldSentToRabbi
