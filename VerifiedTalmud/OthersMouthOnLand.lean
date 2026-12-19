import VerifiedTalmud.Catalog
/-! 5:2:6. Asked. Asked. -/
namespace Talmud.OthersMouthOnLand
open Catalog

def words : List String := ["מִפִּי", "אֲחֵרִים", "בְּקַרְקָעוֹת", "מָהוּ", "שֶׁיְּהֵא", "פָטוּר.", "מִפִּי", "אֲחֵרִים", "מָהוּ", "שֶׁיְּהֵא", "חַיָיב", "אָשָׁם", "בְּכֶסֶף", "שְׁקָלִים."]

abbrev asked5462 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["מִפִּי", "אֲחֵרִים", "בְּקַרְקָעוֹת", "מָהוּ", "שֶׁיְּהֵא", "פָטוּר."]) ∧
    (asked5462 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 6 = ["מָהוּ", "שֶׁיְּהֵא", "חַיָיב", "אָשָׁם", "בְּכֶסֶף", "שְׁקָלִים."]) ∧
    (asked5462 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OthersMouthOnLand
