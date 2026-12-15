import VerifiedTalmud.Catalog
/-! 12b:21. The number codes the reading: 1 she went briskly like a maiden, 2 she concealed her words. Rabbi Elazar gives the first. He reads ha‘alma as the one who concealed her words; the two readings differ. -/
namespace Talmud.TwoMeaningsOfTheMaiden
open Catalog

def words : List String := ["ותאמר", "לה", "בת", "פרעה", "לכי", "וגו'", "א\"ר", "אלעזר", "מלמד", "שהלכה", "בזריזות", "כעלמה", "ר'", "שמואל", "בר", "נחמני", "אמר", "העלמה", "שהעלימה", "את", "דבריה"]

abbrev reading (sage : Person) : Nat := if sage = «rabbi-elazar-b-pedat» then 1 else if sage = «rabbi-shmuel-b-nahmani» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 7).take 2 = ["אלעזר", "מלמד"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 13).take 4 = ["שמואל", "בר", "נחמני", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 9).take 3 = ["שהלכה", "בזריזות", "כעלמה"]) ∧
    (reading «rabbi-elazar-b-pedat» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 17).take 4 = ["העלמה", "שהעלימה", "את", "דבריה"]) ∧
    (reading «rabbi-shmuel-b-nahmani» = 2 ∧ reading «rabbi-elazar-b-pedat» ≠ reading «rabbi-shmuel-b-nahmani») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoMeaningsOfTheMaiden
