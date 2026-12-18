import VerifiedTalmud.Catalog
/-! 3:2:6. For an ordinary conversation distinguish a short absence from going away. The exceptional bodily need is classified as a longer absence even if brief. Compare only the need for immersion. Leave the other acts of preparation outside this test. -/
namespace Talmud.TheShortAbsenceTreatedAsLong
open Catalog

def words : List String := ["תַּנֵּי.", "כֹּהֵן", "שֶׁיָּצָא", "לְדַבֵּר", "עִם", "חֲבֵירוֹ.", "אִם", "לְהַפְלִיג", "טָעוּן", "טְבִילָה.", "אִם", "לְשָׁעָה", "טָעוּן", "קִידּוּשׁ", "יָדַיִם", "וְרַגְלַיִם.", "וּסְ[מִ]יכָה", "לֹא", "שָׁעָה", "קַלָּה", "הִיא.", "שַׁנְיָיא", "הִיא", "סְ[מִ]יכָה", ".", "שֶׁעָשׂוּ", "אוֹתָהּ", "כְּהֶפְלֵג."]

abbrev immerse1860 (distant exceptional : Bool) := distant || exceptional

theorem textualCase (d e : Bool) :
    ((words.drop 6).take 10 = ["אִם", "לְהַפְלִיג", "טָעוּן", "טְבִילָה.", "אִם", "לְשָׁעָה", "טָעוּן", "קִידּוּשׁ", "יָדַיִם", "וְרַגְלַיִם."] ∧
     (words.drop 25).take 3 = ["שֶׁעָשׂוּ", "אוֹתָהּ", "כְּהֶפְלֵג."]) ∧
    (immerse1860 d e ≠ d ↔ d = false ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 21).take 7 = ["שַׁנְיָיא", "הִיא", "סְ[מִ]יכָה", ".", "שֶׁעָשׂוּ", "אוֹתָהּ", "כְּהֶפְלֵג."]) ∧
    (immerse1860 false e = immerse1860 true e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheShortAbsenceTreatedAsLong
