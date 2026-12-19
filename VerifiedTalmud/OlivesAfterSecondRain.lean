import VerifiedTalmud.Catalog
/-! 8:1:5–6. After second rain. Not theft. -/
namespace Talmud.OlivesAfterSecondRain
open Catalog

def paragraph5 : List String := ["וּבְזֵיתִים", "מִשֶּׁתֵּרֵד", "רְבִיעָה", "שְּׁנִיָיה.", "וְלָא", "תַנֵּינָן", "נְמוּשׁוֹת", "מִפְּנֵי", "שֶׁהֵן", "צִינָּה", "וְאֵינָן", "יוֹצְאִין", "אֶלָּא", "בֲּחוּרִים."]
def paragraph6 : List String := ["וְקוֹדֶם", "לָכֵן", "אֵינוֹ", "אָסוּר", "מִשּׁוּם", "גֶּזֶל.", "בְּשִׁיטָּתוֹ", "הֵשִׁיבוּהוּ", "לֹא", "אַתֶּם", "שֶׁאַתֶּם", "אוֹמְרִין", "מִפְּנֵי", "שֶׁהִיא", "צִינָּה", "אֵינָן", "יוֹצְאִין", "אֶלָּא", "בֲּחוּרִין", "שֶׁמִּתּוֹךְ", "שֶׁהוּא", "יוֹדֵעַ", "שֶׁ[אֵין]", "מֵבִיא", "פַּרְנָסָתוֹ", "אַף", "הוּא", "אֵינוֹ", "יוֹצֵא."]

def words : List String := paragraph5 ++ paragraph6
abbrev theft4916 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["וּבְזֵיתִים", "מִשֶּׁתֵּרֵד", "רְבִיעָה", "שְּׁנִיָיה."]) ∧
    (theft4916 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 6 = ["וְקוֹדֶם", "לָכֵן", "אֵינוֹ", "אָסוּר", "מִשּׁוּם", "גֶּזֶל."]) ∧
    (theft4916 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OlivesAfterSecondRain
