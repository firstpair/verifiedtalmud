import VerifiedTalmud.Catalog
/-! 2:1:11. The flag says whether the holy food is a mixture of more than one in a hundred. Mixtures beyond a hundred. -/
namespace Talmud.HolyFoodHeDoesNotEat
open Catalog

def words : List String := ["עַד", "כְּדוֹן", "דָּבָר", "שֶׁהוּא", "מַעֲלֶה", "וּמַתִּיר", "לְהֶדְיוֹט.", "דָּבָר", "שֶׁהוּא", "מַעֲלֶה", "וּמַתִּיר", "לַגָּבוֹהַּ.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא", "וְאַחַר", "יֹאכַל", "מִן", "הַקֳּדָשִׁים", "כִּי", "לַחְמוֹ", "הוּא.", "יֵשׁ", "לָךְ", "קֳדָשִׁים", "שֶׁאֵינוֹ", "אוֹכֵל", "בָּהֶן", "פְּרָט", "לְעֵירוּבִין", "וּלְיֶתֶר", "מִמֵּאָה."]

abbrev eats2595 (mixedOverHundred : Bool) : Bool := !mixedOverHundred

theorem textualCase  :
    ((words.drop 7).take 5 = ["דָּבָר", "שֶׁהוּא", "מַעֲלֶה", "וּמַתִּיר", "לַגָּבוֹהַּ."]) ∧
    (eats2595 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 10 = ["יֵשׁ", "לָךְ", "קֳדָשִׁים", "שֶׁאֵינוֹ", "אוֹכֵל", "בָּהֶן", "פְּרָט", "לְעֵירוּבִין", "וּלְיֶתֶר", "מִמֵּאָה."]) ∧
    (eats2595 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HolyFoodHeDoesNotEat
