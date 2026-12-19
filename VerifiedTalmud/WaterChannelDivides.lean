import VerifiedTalmud.Catalog
/-! 2:2:2. None. Divides. -/
namespace Talmud.WaterChannelDivides
open Catalog

def words : List String := ["הלכה:", "הֲווֹן", "בְּעִי", "מֵימָר", "וְלָא", "פְלִיגִין.", "אַשְׁכַּחַת", "תַּנִּי", "אַמַּת", "הַמָּיִם", "הַקְּבוּעָה", "הֲרֵי", "זוּ", "מַפְסֶקֶת."]

abbrev divides5459 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 5 = ["הֲווֹן", "בְּעִי", "מֵימָר", "וְלָא", "פְלִיגִין."]) ∧
    (divides5459 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 8 = ["אַשְׁכַּחַת", "תַּנִּי", "אַמַּת", "הַמָּיִם", "הַקְּבוּעָה", "הֲרֵי", "זוּ", "מַפְסֶקֶת."]) ∧
    (divides5459 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaterChannelDivides
