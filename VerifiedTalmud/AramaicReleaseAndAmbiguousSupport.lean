import VerifiedTalmud.Catalog
/-! 6:5:2–3. The two commands for divorce count alike. The classifier recognizes only the explicit formulas in this passage. The gloss allows a reading about sustenance. None of the words in the four ambiguous alternatives is either recognized command. -/
namespace Talmud.AramaicReleaseAndAmbiguousSupport
open Catalog

def paragraph2 : List String := ["הלכה:", "הָאוֹמֵר", "כִּתְבוּ", "גֵט", "וּתְנוּ", "לְאִשְׁתִּי", "כול׳.", "הָאוֹמֵר.", "תְּרָכוּהָ.", "כְּאוֹמֵר.", "גֵּירְשׁוּהָ."]
def paragraph3 : List String := ["פִּטְּרוּהָ", "פַּרְנְסוּהָ", "עֲשׂוּ", "לָהּ", "כַּנֵּימוֹס", "עֲשׂוּ", "לָהּ", "כְּרָאוּי", "לֹא", "אָמַר", "כְּלוּם.", "אֲנִי", "אוֹמֵר.", "לִמְזוֹנוֹת."]

def words : List String := paragraph2 ++ paragraph3
abbrev explicit377 (s : String) := s == "תְּרָכוּהָ." || s == "גֵּירְשׁוּהָ."

theorem textualCase  :
    ((words.drop 8).take 3 = ["תְּרָכוּהָ.", "כְּאוֹמֵר.", "גֵּירְשׁוּהָ."]) ∧
    (explicit377 (words[8]?.getD "") = true ∧ explicit377 (words[10]?.getD "") = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 14 = ["פִּטְּרוּהָ", "פַּרְנְסוּהָ", "עֲשׂוּ", "לָהּ", "כַּנֵּימוֹס", "עֲשׂוּ", "לָהּ", "כְּרָאוּי", "לֹא", "אָמַר", "כְּלוּם.", "אֲנִי", "אוֹמֵר.", "לִמְזוֹנוֹת."]) ∧
    (((words.drop 11).take 8).any explicit377 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AramaicReleaseAndAmbiguousSupport
