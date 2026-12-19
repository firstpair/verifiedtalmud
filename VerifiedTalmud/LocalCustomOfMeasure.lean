import VerifiedTalmud.Catalog
/-! 5:5:3. Follow custom. Follow custom. -/
namespace Talmud.LocalCustomOfMeasure
open Catalog

def words : List String := ["מָקוֹם", "שֶׁנָּהֲגוּ", "לָמוֹד", "בַּדַּקָּה", "לֹא", "יָמוֹד", "בַּגַּסָּה.", "בַּגַּסָּה", "לֹא", "יָמוֹד", "בַּדַּקָּה.", "לִמְחוֹק", "לֹא", "יִגְדּוֹשׁ.", "לִגְדּוֹשׁ", "לֹא", "יִמְחוֹק."]

abbrev custom4247 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["מָקוֹם", "שֶׁנָּהֲגוּ", "לָמוֹד", "בַּדַּקָּה", "לֹא", "יָמוֹד", "בַּגַּסָּה."]) ∧
    (custom4247 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 6 = ["לִמְחוֹק", "לֹא", "יִגְדּוֹשׁ.", "לִגְדּוֹשׁ", "לֹא", "יִמְחוֹק."]) ∧
    (custom4247 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LocalCustomOfMeasure
