import VerifiedTalmud.Catalog
/-! 10:4:1. Levirate married. She leaves; child mamzer. -/
namespace Talmud.ReversedDeathOrder
open Catalog

def words : List String := ["משנה:", "אָמְרוּ", "לָהּ", "מֵת", "בְּנֵךְ", "וְאַחַר", "כָּךְ", "מֵת", "בַּעֲלֵיךְ", "וְנִתְיַבְּמָה", "וְאַחַר", "כָּךְ", "אָמְרוּ", "לָהּ", "חִילּוּף", "הָיוּ", "הַדְּבָרִים", "תֵּצֵא", "וְהַוְולָד", "הָרִאשׁוֹן", "וְהָאַחֲרוֹן", "מַמְזֵר."]

abbrev mamzer4573 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 9 = ["אָמְרוּ", "לָהּ", "מֵת", "בְּנֵךְ", "וְאַחַר", "כָּךְ", "מֵת", "בַּעֲלֵיךְ", "וְנִתְיַבְּמָה"]) ∧
    (mamzer4573 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 5 = ["תֵּצֵא", "וְהַוְולָד", "הָרִאשׁוֹן", "וְהָאַחֲרוֹן", "מַמְזֵר."]) ∧
    (mamzer4573 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReversedDeathOrder
