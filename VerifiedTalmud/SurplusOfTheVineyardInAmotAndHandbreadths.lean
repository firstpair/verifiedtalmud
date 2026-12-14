import VerifiedTalmud.Catalog
/-! 7:2:5. Four amot at six handbreadths to the amah. A trellis gap leaves six handbreadths; the surround leaves four amot, four times as much. -/
namespace Talmud.SurplusOfTheVineyardInAmotAndHandbreadths
open Catalog

def words : List String := ["מוֹתָר", "מָחוֹל", "הַכֶּרֶם", "אַרְבַּע", "אַמּוֹת", "מוֹתָר", "חָרְבַּן", "הַכֶּרֶם", "אַרְבַּע", "אַמּוֹת", "מוֹתָר", "פִּיסְקֵי", "עָרִיס", "שִׁשָּׁה", "טְפָחִים", "מוֹתָר", "הַפִּיפִּיָירוֹת", "שִׁשָּׁה", "טְפָחִים."]

abbrev handsPerAmah : Nat := 6

theorem textualCase (m : Nat) :
    ((words.drop 0).take 5 = ["מוֹתָר", "מָחוֹל", "הַכֶּרֶם", "אַרְבַּע", "אַמּוֹת"]) ∧
    (m = 4 * handsPerAmah → m = 24) := by
  refine ⟨by decide, ?_⟩
  unfold handsPerAmah
  omega

theorem consequence (m p : Nat) :
    ((words.drop 10).take 5 = ["מוֹתָר", "פִּיסְקֵי", "עָרִיס", "שִׁשָּׁה", "טְפָחִים"]) ∧
    (m = 4 * handsPerAmah → p = 6 → m = 4 * p) := by
  refine ⟨by decide, ?_⟩
  unfold handsPerAmah
  omega

end Talmud.SurplusOfTheVineyardInAmotAndHandbreadths
