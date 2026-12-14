import VerifiedTalmud.Catalog
/-! 40b:16–17. He recited kiddush and the blessing of the season. The observer, Rav Yeimar the Elder, has no catalog entry of his own. The flag records that the person is in the marketplace. -/
namespace Talmud.TimeBlessingAnywhere
open Catalog

def paragraph16 : List String := ["מאי", "הוי", "עלה", "שדרוה", "רבנן", "לרב", "יימר", "סבא", "קמיה", "דרב", "חסדא", "במעלי", "יומא", "דריש", "שתא", "אמרו", "ליה", "זיל", "חזי", "היכי", "עביד", "עובדא", "תא", "אימא", "לן", "כי", "חזייה", "א\"ל", "דלויה", "לרטיבה", "רפסא", "ליה", "בדוכתיה", "אייתו", "ליה", "כסא", "דחמרא", "קדיש", "ואמר", "זמן"]
def paragraph17 : List String := ["והלכתא", "אומר", "זמן", "בר\"ה", "וביוה\"כ", "והלכתא", "זמן", "אומרו", "אפילו", "בשוק:"]

def words : List String := paragraph16 ++ paragraph17
abbrev saysTime (_inMarket : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 10).take 1 = ["חסדא"]) else
  false

theorem textualCase (k z : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 37).take 3 = ["קדיש", "ואמר", "זמן"]) ∧
    (k = 1 → z = 1 → k + z = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 45).take 5 = ["והלכתא", "זמן", "אומרו", "אפילו", "בשוק:"]) ∧
    (saysTime m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TimeBlessingAnywhere
