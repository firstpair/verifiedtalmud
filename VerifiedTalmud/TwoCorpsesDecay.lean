import VerifiedTalmud.Catalog
/-! 51a:4–5. A true flag means the two corpses were buried together. The objector Rav Natan is not linked. Measure the decayed matter of each corpse in one unit, with the ladleful as their total. -/
namespace Talmud.TwoCorpsesDecay
open Catalog

def paragraph4 : List String := ["אמר", "רב", "שמואל", "בר", "אבא", "א\"ר", "יוחנן", "שני", "מתים", "שקברן", "זה", "עם", "זה", "נעשו", "גלגלין", "זה", "לזה", "מתיב", "רב", "נתן", "רקב", "הבא", "מב'", "מתים", "טמא"]
def paragraph5 : List String := ["אמר", "רבא", "שקברו", "זה", "בפני", "עצמו", "וזה", "בפני", "עצמו", "והרקיבו", "ועמדו", "על", "מלא", "תרווד", "רקב"]

def words : List String := paragraph4 ++ paragraph5
abbrev decayImpure (together : Bool) := !together

def inPassage (p : Person) : Bool :=
  if p = «rav-shmuel-b-abba» then decide ((words.drop 2).take 3 = ["שמואל", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  if p = «rava» then decide ((words.drop 26).take 1 = ["רבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-shmuel-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 10 = ["שני", "מתים", "שקברן", "זה", "עם", "זה", "נעשו", "גלגלין", "זה", "לזה"]) ∧
    (decayImpure t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b ladle : Nat) :
    (inPassage «rav-shmuel-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 27).take 7 = ["שקברו", "זה", "בפני", "עצמו", "וזה", "בפני", "עצמו"]) ∧
    (a + b = ladle → a ≤ ladle ∧ b ≤ ladle) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoCorpsesDecay
