import VerifiedTalmud.Catalog
/-! 3:9:3. Reason. Trespass. -/
namespace Talmud.EveryMatterOfTrespass
open Catalog

def words : List String := ["וּמַה", "טַעֲמוֹן", "דְּבֵית", "שַׁמַּי.", "עַל", "כָּל", "דְּבַר", "פֶּשַׁע.", "מַה", "מְקַיְימִין", "בֵּית", "הִלֵּל.", "עַל", "כָּל", "דְּבַר", "פֶּשַׁע.", "יָכוֹל", "אֵין", "לִי", "אֶלָּא", "הוּא.", "כול׳."]

abbrev asked5450 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["וּמַה", "טַעֲמוֹן", "דְּבֵית", "שַׁמַּי."]) ∧
    (asked5450 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["עַל", "כָּל", "דְּבַר", "פֶּשַׁע."]) ∧
    (asked5450 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EveryMatterOfTrespass
