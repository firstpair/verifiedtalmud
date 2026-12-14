import VerifiedTalmud.Catalog
/-! 3:5:9. Readings: 0 אובין, 1 אוביל. Glosses: 1 “we understand”, 2 “we bring”. Rebbi Aqiba is the Tanna of the mishna. Some teachers read אוביל, glossed “we bring”. -/
namespace Talmud.WeUnderstandOrWeBring
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "עֲקִיבָה", "אֲנִי", "אוֹבִין", "לְפָנֶיךָ", "כול׳.", "אֲנָן", "תַּנִּינָן.", "אוֹבִין.", "אִית", "תַּנֵּי.", "אוֹבִיל", "לְפָנֶיךָ.", "מָאן", "דָּמַר.", "אוֹבִין.", "נָבִין.", "וּמָאן", "דָּמַר.", "אוֹבִיל.", "נְיַיבֵּל."]

abbrev gloss (reading : Nat) : Nat := if reading = 0 then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 3 = ["אָמַר", "רִבִּי", "עֲקִיבָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 14).take 4 = ["מָאן", "דָּמַר.", "אוֹבִין.", "נָבִין."]) ∧
    (gloss 0 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 18).take 4 = ["וּמָאן", "דָּמַר.", "אוֹבִיל.", "נְיַיבֵּל."]) ∧
    (gloss 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WeUnderstandOrWeBring
