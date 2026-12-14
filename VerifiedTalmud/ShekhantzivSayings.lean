import VerifiedTalmud.Catalog
/-! 28b:8. The introductory formula occurs three times. Count one saying for each occurrence. The saying likens death to a debt and suffering to its interest. Amounts are natural numbers in one unit. -/
namespace Talmud.ShekhantzivSayings
open Catalog

def words : List String := ["ואמר", "רבא", "נשי", "דשכנציב", "אמרן", "רהיט", "ונפיל", "אמעברא", "ויזופתא", "יזיף", "ואמר", "רבא", "נשי", "דשכנציב", "אמרן", "אחנא", "תגרי", "אזבזגי", "מיבדקו", "ואמר", "רבא", "נשי", "דשכנציב", "אמרן", "מותא", "כי", "מותא", "ומרעין", "חיבוליא"]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["ואמר", "רבא", "נשי", "דשכנציב", "אמרן"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p i : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 24).take 5 = ["מותא", "כי", "מותא", "ומרעין", "חיבוליא"]) ∧
    (p ≤ p + i) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ShekhantzivSayings
