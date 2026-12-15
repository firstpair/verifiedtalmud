import VerifiedTalmud.Catalog
/-! 3:1:13. The flag marks solid pigments; the number is how many permitted parts there are to one forbidden part. Pigments mixed with pigments are nullified in two hundred. The arguments are as before. Fluid dyes are nullified by a simple majority, modeled as more permitted than forbidden parts. -/
namespace Talmud.PigmentsInTwoHundred
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן", "סַמְמָנִין", "בְּסַמְמָנִין", "בְּטֵילִין", "בְּמָאתַיִם.", "מֵי", "צְבָעִים", "בְּמֵי", "צְבָעִים", "בְּטֵילִין", "בְּרוֹב."]

abbrev nullified (solidPigment : Bool) (ratio : Nat) : Bool := if solidPigment then decide (200 ≤ ratio) else decide (1 < ratio)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 3 = ["סַמְמָנִין", "בְּסַמְמָנִין", "בְּטֵילִין"]) ∧
    (nullified true 200 = true ∧ nullified true 199 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 5 = ["מֵי", "צְבָעִים", "בְּמֵי", "צְבָעִים", "בְּטֵילִין"]) ∧
    (nullified false 2 = true ∧ nullified false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PigmentsInTwoHundred
