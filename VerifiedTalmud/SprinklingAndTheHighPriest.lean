import VerifiedTalmud.Catalog
/-! 14a:3–4. Count sprinkling the blood, burning the incense, trimming the lamps and offering the head and the leg as one service each. The High Priest is sprinkled during the seven days. On Rabbi Akiva’s view sprinkling on a pure person makes him impure, so he could not serve. -/
namespace Talmud.SprinklingAndTheHighPriest
open Catalog

def paragraph3 : List String := ["מתני׳", "כל", "שבעת", "הימים", "הוא", "זורק", "את", "הדם", "ומקטיר", "את", "הקטורת", "ומיטיב", "את", "הנרות", "ומקריב", "את", "הראש", "ואת", "הרגל", "ושאר", "כל", "הימים", "אם", "רצה", "להקריב", "מקריב", "שכהן", "גדול", "מקריב", "חלק", "בראש", "ונוטל", "חלק", "בראש"]
def paragraph4 : List String := ["גמ׳", "מאן", "תנא", "אמר", "רב", "חסדא", "דלא", "כרבי", "עקיבא", "דאי", "ר\"ע", "הא", "אמר", "טהור", "שנפלה", "עליו", "הזאה", "טמאתו", "היכי", "עביד", "עבודה"]

def words : List String := paragraph3 ++ paragraph4
abbrev fitToServe (sprinkled likeAkiva : Bool) := !(sprinkled && likeAkiva)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 37).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 41).take 2 = ["כרבי", "עקיבא"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 5).take 14 = ["זורק", "את", "הדם", "ומקטיר", "את", "הקטורת", "ומיטיב", "את", "הנרות", "ומקריב", "את", "הראש", "ואת", "הרגל"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 47).take 5 = ["טהור", "שנפלה", "עליו", "הזאה", "טמאתו"]) ∧
    (fitToServe true a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SprinklingAndTheHighPriest
