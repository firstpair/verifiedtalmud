import VerifiedTalmud.Catalog
/-! 24a:12. One is called Graciousness and one Binders. The first flag marks scholars of the Land of Israel and the second their discussion of halakha. Those of Babylonia are the Binders. -/
namespace Talmud.TwoStavesGraciousnessAndBinders
open Catalog

def words : List String := ["א\"ר", "אושעיא", "מאי", "דכתיב", "(זכריה", "יא,", "ז)", "ואקח", "לי", "(את)", "שני", "מקלות", "לאחד", "קראתי", "נועם", "ולאחד", "קראתי", "חובלים", "נועם", "אלו", "ת\"ח", "שבארץ", "ישראל", "שמנעימין", "זה", "לזה", "בהלכה", "חובלים", "אלו", "ת\"ח", "שבבבל", "שמחבלים", "זה", "לזה", "בהלכה"]

abbrev gracious (inTheLand discussingHalakha : Bool) := inTheLand && discussingHalakha

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 1).take 1 = ["אושעיא"]) else
  false

theorem textualCase (g b : Nat) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 10).take 8 = ["שני", "מקלות", "לאחד", "קראתי", "נועם", "ולאחד", "קראתי", "חובלים"]) ∧
    (g = 1 → b = 1 → g + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 18).take 6 = ["נועם", "אלו", "ת\"ח", "שבארץ", "ישראל", "שמנעימין"]) ∧
    (gracious true true = true ∧ gracious false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoStavesGraciousnessAndBinders
