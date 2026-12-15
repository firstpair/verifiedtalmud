import VerifiedTalmud.Catalog
/-! 2:3:3. The first flag marks that the night stars can be seen, the second that sunlight can. The inference is that the stars must be visible from inside. The flags are as before. The mishna’s “even if the stars are not visible” speaks of the sun’s rays, not of the night stars, whose visibility the model keeps as the condition. -/
namespace Talmud.StarsOfTheSunInTheSukkah
open Catalog

def words : List String := ["הָדָא", "אָמְרָה.", "צְרִיכִין", "הַכּוֹכָבִים", "שֶׁיְּהוּ", "נִרָאִין", "מִתּוֹכָהּ.", "רִבִּי", "לֵוִי", "בְשֵׁם", "רִבִּי", "חָמָא", "בַּר", "חֲנִינָה.", "בְּכוֹכְבֵי", "חַמָּה", "שָׁנוּ."]

abbrev qualifiedDense (seesNightStars seesSunlight : Bool) : Bool := seesNightStars

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 7).take 3 = ["רִבִּי", "לֵוִי", "בְשֵׁם"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 10).take 4 = ["רִבִּי", "חָמָא", "בַּר", "חֲנִינָה."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 2).take 5 = ["צְרִיכִין", "הַכּוֹכָבִים", "שֶׁיְּהוּ", "נִרָאִין", "מִתּוֹכָהּ."]) ∧
    (qualifiedDense true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 14).take 3 = ["בְּכוֹכְבֵי", "חַמָּה", "שָׁנוּ."]) ∧
    (qualifiedDense false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StarsOfTheSunInTheSukkah
