import VerifiedTalmud.Catalog
/-! 44b:14. Count the sides covered. A man is covered in front, a woman in front and behind. The first flag marks Rabbi Yehuda’s view, the second a woman. A man is stoned naked and a woman is not; on Rabbi Yehuda’s view neither is stripped bare. -/
namespace Talmud.CoveredFrontAndBack
open Catalog

def words : List String := ["מתני׳", "היה", "רחוק", "מבית", "הסקילה", "ארבע", "אמות", "מפשיטין", "אותו", "את", "בגדיו", "האיש", "מכסין", "אותו", "מלפניו", "והאשה", "מלפניה", "ומאחריה", "דברי", "רבי", "יהודה", "וחכ\"א", "האיש", "נסקל", "ערום", "ואין", "האשה", "נסקלת", "ערומה:"]

abbrev coveredSides (yehudaView woman : Bool) : Nat := if woman then 2 else if yehudaView then 1 else 0
abbrev strippedBare (yehudaView woman : Bool) := !yehudaView && !woman

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 3 = ["דברי", "רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 7 = ["האיש", "מכסין", "אותו", "מלפניו", "והאשה", "מלפניה", "ומאחריה"]) ∧
    (coveredSides true false = 1 ∧ coveredSides true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 7 = ["האיש", "נסקל", "ערום", "ואין", "האשה", "נסקלת", "ערומה:"]) ∧
    (strippedBare false false = true ∧ strippedBare false true = false ∧ strippedBare true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.CoveredFrontAndBack
