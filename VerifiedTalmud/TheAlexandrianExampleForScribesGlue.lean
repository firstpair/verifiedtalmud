import VerifiedTalmud.Catalog
/-! 3:1:9. Read the opening two words as the lemma for scribes’ glue. The next word localizes the example to Alexandria. Preserve the pointed tokens. The final two words are the dough phrase in the aligned reading of tubs of dough. This verifies the location of the phrase without generalizing from Alexandria. -/
namespace Talmud.TheAlexandrianExampleForScribesGlue
open Catalog

def words : List String := ["וְקוֹלָּן", "שֶׁלְּסוֹפְרִין.", "בְּאַלֶכְסַנְדְּרִיָּאה", "עָבְדִין", "אַמְבַּטִּיּוֹת", "שֶׁל", "בָּצֵק."]

abbrev head1152 := words.take 2
abbrev place1152 := (words.drop 2).take 1
abbrev practice1152 := words.drop 3

theorem textualCase  :
    ((words.drop 0).take 7 = ["וְקוֹלָּן", "שֶׁלְּסוֹפְרִין.", "בְּאַלֶכְסַנְדְּרִיָּאה", "עָבְדִין", "אַמְבַּטִּיּוֹת", "שֶׁל", "בָּצֵק."]) ∧
    (head1152 ++ place1152 ++ practice1152 = words ∧ place1152.length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 5 = ["בְּאַלֶכְסַנְדְּרִיָּאה", "עָבְדִין", "אַמְבַּטִּיּוֹת", "שֶׁל", "בָּצֵק."]) ∧
    (practice1152.length = 4 ∧ practice1152.drop 2 = words.drop 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheAlexandrianExampleForScribesGlue
