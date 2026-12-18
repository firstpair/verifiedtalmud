import VerifiedTalmud.Catalog
/-! 3:9:3. The flag says whether it is a house of mourning. Yes. -/
namespace Talmud.NoFlutesForMourners
open Catalog

def words : List String := ["תַּנֵּי.", "אֵין", "מוֹלִיכִין", "חֲלִילִין", "לְבֵית", "הֶאָבֵל.", "אֲבָל", "מוֹלִיכִין", "חֲלִילִין", "לְבֵית", "הַשִּׂמְחָה", "וּלְבֵית", "הַמִּשְׁתֶּה."]

abbrev flutes2819 (mourning : Bool) : Bool := !mourning

theorem textualCase  :
    ((words.drop 1).take 5 = ["אֵין", "מוֹלִיכִין", "חֲלִילִין", "לְבֵית", "הֶאָבֵל."]) ∧
    (flutes2819 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 7 = ["אֲבָל", "מוֹלִיכִין", "חֲלִילִין", "לְבֵית", "הַשִּׂמְחָה", "וּלְבֵית", "הַמִּשְׁתֶּה."]) ∧
    (flutes2819 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoFlutesForMourners
