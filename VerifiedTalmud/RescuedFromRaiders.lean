import VerifiedTalmud.Catalog
/-! 10:2:2. Keeps. His. -/
namespace Talmud.RescuedFromRaiders
open Catalog

def words : List String := ["הלכה:", "נָטְלוּ", "מוֹכְסִין", "כול׳.", "תַּנֵּי.", "הַמַּצִּיל", "מִן", "הַגַּיִיס", "מִן", "הַדְּלֵיקָה", "מִשְּׁנוּנִית", "הַיָּם", "מִשְּׁלוּלִית", "הַנָּהָר", "הֲרֵי", "אֵילּוּ", "שֶׁלּוֹ."]

abbrev keeps4248 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 5 = ["הַמַּצִּיל", "מִן", "הַגַּיִיס", "מִן", "הַדְּלֵיקָה"]) ∧
    (keeps4248 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["מִשְּׁלוּלִית", "הַנָּהָר", "הֲרֵי", "אֵילּוּ", "שֶׁלּוֹ."]) ∧
    (keeps4248 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RescuedFromRaiders
