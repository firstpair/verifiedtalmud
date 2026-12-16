import VerifiedTalmud.Catalog
/-! 8:5:7. The parenthetical and bracketed versions retain the predicate of praise and the reference to the person consulted, but change both surrounding terms. The condemnation of the questioner is outside both sets of editorial delimiters. -/
namespace Talmud.TwoReadingsOfTheUrgencyTeaching
open Catalog

def words : List String := ["תַּנֵּי.", "(הַדַּיִין", "מְשׁוּבָּח.", "וְהַנִּשְׁאַל", "מְעַתֵּד.)", "[הַזָּרִיז", "מְשׁוּבָּח.", "וְהַנִּשְׁאַל", "מְגוּנֶּה]", "וְהַשּׁוֹאֵל", "הֲרֵי", "זֶה", "שׁוֹפֵךְ", "דָּמִים."]

abbrev earlier451 := (words.drop 1).take 4
abbrev amended451 := (words.drop 5).take 4

theorem textualCase  :
    ((words.drop 1).take 4 = ["(הַדַּיִין", "מְשׁוּבָּח.", "וְהַנִּשְׁאַל", "מְעַתֵּד.)"] ∧
     (words.drop 5).take 4 = ["[הַזָּרִיז", "מְשׁוּבָּח.", "וְהַנִּשְׁאַל", "מְגוּנֶּה]"]) ∧
    ((earlier451.drop 1).take 2 = (amended451.drop 1).take 2 ∧ earlier451.head? ≠ amended451.head? ∧ earlier451.getLast? ≠ amended451.getLast?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["וְהַשּׁוֹאֵל", "הֲרֵי", "זֶה", "שׁוֹפֵךְ", "דָּמִים."]) ∧
    (words.drop 9 = ["וְהַשּׁוֹאֵל","הֲרֵי","זֶה","שׁוֹפֵךְ","דָּמִים."]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReadingsOfTheUrgencyTeaching
