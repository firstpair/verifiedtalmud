import VerifiedTalmud.Catalog
/-! 10:7:4. Only the diversion of attention matters. Another group that kept its attention is not forbidden after midnight. -/
namespace Talmud.DistractionNotMidnight
open Catalog

def words : List String := ["אִית", "לָךְ", "מֵימַר.", "שֶׁעָבַר", "חַצּוֹת.", "לָא", "מִפְּנֵי", "הִסִּיעַ", "דַּעַת.", "הֲוֵיי.", "לֵית", "טַעֲמָא", "(דְלָא)", "[אֶלָּא]", "מִפְּנֵי", "הִסִּיעַ", "דַּעַת."]

abbrev forbidden2197 (distracted _pastMidnight : Bool) := distracted

theorem textualCase (d m : Bool) :
    ((words.drop 10).take 7 = ["לֵית", "טַעֲמָא", "(דְלָא)", "[אֶלָּא]", "מִפְּנֵי", "הִסִּיעַ", "דַּעַת."]) ∧
    (forbidden2197 d m = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

theorem consequence  :
    ((words.drop 0).take 5 = ["אִית", "לָךְ", "מֵימַר.", "שֶׁעָבַר", "חַצּוֹת."]) ∧
    (forbidden2197 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DistractionNotMidnight
