import VerifiedTalmud.Catalog
/-! 59a:3. Add the eggs, nuts and caper berries as counted in the statement. Compare two of the listed counts. The season and the empty stomach are conditions of the warning, not quantities. -/
namespace Talmud.YosefSummerDiet
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "האי", "מאן", "דאכיל", "שיתסרי", "ביעי", "וארבעי", "אמגוזי", "ושב", "בוטיתא", "דפרחי", "ושתי", "רביעתא", "דדובשא", "בתקופת", "תמוז", "אליבא", "ריקנא", "מתעקר", "תליא", "דליביה"]

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 1 = ["יוסף"]) else
  false

theorem textualCase (e n c : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 6).take 7 = ["שיתסרי", "ביעי", "וארבעי", "אמגוזי", "ושב", "בוטיתא", "דפרחי"]) ∧
    (e = 16 → n = 40 → c = 7 → e + n + c = 63) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e n : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 16).take 4 = ["בתקופת", "תמוז", "אליבא", "ריקנא"]) ∧
    (e = 16 → n = 40 → e < n ∧ n - e = 24) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.YosefSummerDiet
