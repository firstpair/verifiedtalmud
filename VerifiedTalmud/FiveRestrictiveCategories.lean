import VerifiedTalmud.Catalog
/-! 3:4:4. The first flag marks an item on the list (costos, hollowed squash, alley, convert, vulgar), the second a purity question. The list is restrictive. Rebbi Joḥanan, who says it, is left unnamed because his name is followed by a full stop in the text. Two vessels (costos and hollowed squash) and three others (alley, convert, vulgar) make five. -/
namespace Talmud.FiveRestrictiveCategories
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "כּוֹשְׁתְּ", "וְקֲירוּיָה", "וּמָבוֹי", "וְגֵר", "וְעַם", "הָאָרֶץ.", "חוֹמָרִין."]

abbrev restrictive (onList inPurityLaw : Bool) : Bool := onList && inPurityLaw
abbrev listed (vessels others : Nat) : Nat := vessels + others

theorem textualCase (p : Bool) :
    ((words.drop 3).take 5 = ["כּוֹשְׁתְּ", "וְקֲירוּיָה", "וּמָבוֹי", "וְגֵר", "וְעַם"]) ∧
    (restrictive true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (n : Nat) :
    ((words.drop 3).take 5 = ["כּוֹשְׁתְּ", "וְקֲירוּיָה", "וּמָבוֹי", "וְגֵר", "וְעַם"]) ∧
    (listed 2 3 = 5 ∧ listed 2 n = n + 2) := by
  refine ⟨by decide, ?_⟩
  unfold listed
  omega

end Talmud.FiveRestrictiveCategories
