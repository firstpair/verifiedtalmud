import VerifiedTalmud.Catalog
/-! 9:2:8–9. No three lands. Eats until Judean hills. -/
namespace Talmud.NoThreeLandsInSyria
open Catalog

def paragraph8 : List String := ["תַּנֵּי", "אֵין", "בְּסוּרִיָּא", "שָׁלֹשׁ", "אֲרָצוֹת."]
def paragraph9 : List String := ["אִיתָא", "חָמִי", "אִילֵּין", "עֵמֶק", "שֶׁבִּיהוּדָה", "אֵינוֹ", "אוֹכֵל", "עַד", "הַר", "יְהוּדָה", "וְעֵמֶק", "שֶׁבְּגָלִיל", "אוֹכֵל", "עַד", "הַר", "יְהוּדָה."]

def words : List String := paragraph8 ++ paragraph9
abbrev lands4488 : Nat := 3

theorem textualCase  :
    ((words.drop 0).take 5 = ["תַּנֵּי", "אֵין", "בְּסוּרִיָּא", "שָׁלֹשׁ", "אֲרָצוֹת."]) ∧
    (lands4488 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 6 = ["וְעֵמֶק", "שֶׁבְּגָלִיל", "אוֹכֵל", "עַד", "הַר", "יְהוּדָה."]) ∧
    (lands4488 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoThreeLandsInSyria
