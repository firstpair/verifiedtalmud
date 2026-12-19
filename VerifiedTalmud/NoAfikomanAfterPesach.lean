import VerifiedTalmud.Catalog
/-! 10:6:1. May drink. The flag says whether between them. -/
namespace Talmud.NoAfikomanAfterPesach
open Catalog

def words : List String := ["משנה:", "מָזְגוּ", "לוֹ", "כוֹס", "שְׁלִישִׁי", "מְבָרֵךְ", "עַל", "מְזוֹנוֹ.", "רְבִיעִ", "גוֹמֵר", "עָלָיו", "אֶת", "הַהַלֵּל", "וְאוֹמֵר", "עָלָיו", "בִּרְכַּת", "הַשִּׁיר.", "בֵּין", "הַכּוֹסוֹת", "הַלָּלוּ", "אִם", "רוֹצֶה", "לִשְׁתּוֹת", "יִשְׁתֶּה.", "בֵּין", "שְׁלִישִׁי", "לִרְבִיעִי", "לֹא", "יִשְׁתֶּה:", "אֵין", "מַפְטִירִין", "אַחַר", "הַפֶּסַח", "אֲפִיקוֹמָן."]

abbrev drink5461 (thirdFourth : Bool) : Bool := !thirdFourth

theorem textualCase  :
    ((words.drop 17).take 7 = ["בֵּין", "הַכּוֹסוֹת", "הַלָּלוּ", "אִם", "רוֹצֶה", "לִשְׁתּוֹת", "יִשְׁתֶּה."]) ∧
    (drink5461 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 5 = ["בֵּין", "שְׁלִישִׁי", "לִרְבִיעִי", "לֹא", "יִשְׁתֶּה:"]) ∧
    (drink5461 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoAfikomanAfterPesach
