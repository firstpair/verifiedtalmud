import VerifiedTalmud.Catalog
/-! 5:5:4. The flag marks an injury to the mother. The statement is reported by Rabbi Yasa, taken as Rabbi Assi, in the name of Rabbi Yoḥanan. The mother goes free through her own tooth or eye. The fetus does not go free with her. -/
namespace Talmud.FetusesNotFreedByToothAndEye
open Catalog

def words : List String := ["רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "עוֹבָרִין", "אֵין", "יוֹצְאִין", "בְּשֵׁן", "וָעַיִן.", "נִיחָא", "בְּשֵׁן.", "וָעַיִן.", "אָמַר", "רִבִּי", "יֹסֵא", "בִּירִבִּי", "בּוּן.", "כֵּינִי", "מַתְנִיתָא.", "עוֹבָרִין", "אֵין", "יוֹצְאִין", "בְּשֵׁן", "וָעַיִן", "שֶׁל", "אִמָּן."]

abbrev fetusFreed (motherInjured : Bool) := false
abbrev motherFreed (injured : Bool) := injured

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 0).take 3 = ["רִבִּי", "יָסָא", "בְשֵׁם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 5 = ["עוֹבָרִין", "אֵין", "יוֹצְאִין", "בְּשֵׁן", "וָעַיִן."]) ∧
    (fetusFreed m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 7 = ["עוֹבָרִין", "אֵין", "יוֹצְאִין", "בְּשֵׁן", "וָעַיִן", "שֶׁל", "אִמָּן."]) ∧
    (motherFreed true = true ∧ fetusFreed i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.FetusesNotFreedByToothAndEye
