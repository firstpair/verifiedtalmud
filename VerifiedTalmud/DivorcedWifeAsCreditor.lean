import VerifiedTalmud.Catalog
/-! 10:1:3. The flag says whether she was divorced. The first wife. -/
namespace Talmud.DivorcedWifeAsCreditor
open Catalog

def words : List String := ["לֹא", "אָמַר", "אֶלָּא", "מֵתָה.", "הָא", "נִתְגָּרְשָׁה", "כְּבַעַל", "חוֹב", "הִיא.", "כְּהָדָא", "דְתַנֵּי.", "נָשָׂא", "אִשָּׁה", "וְכָתַב", "לָהּ", "כְּתוּבָּה.", "גֵּירְשָׁהּ", "וְלֹא", "נָתַן", "לָהּ", "כְּתוּבָּה.", "נָשָׂא", "אֲחֶרֶת", "וְכָתַב", "לָהּ", "כְּתוּבָּה.", "הֶחֱזִיר", "אֶת", "הָרִאשׁוֹנָה", "וְכָתַב", "לָהּ", "כְּתוּבָּה", "עַל", "כְּתוּבָּתָהּ", "הָרִאשׁוֹנָה.", "שֶׁלָּרִאשׁוֹנָה", "קוֹדֶמֶת", "לַשְּׁנִיָיה", "וְיוֹרְשֶׁיהָ.", "וְהַשְּׁנִיָיה", "וְיוֹרְשֶׁיהָ", "קוֹדְמִין", "לְיוֹרְשֵׁי", "הָרִאשׁוֹנָה."]

abbrev creditor2712 (divorced : Bool) : Bool := divorced

theorem textualCase  :
    ((words.drop 0).take 9 = ["לֹא", "אָמַר", "אֶלָּא", "מֵתָה.", "הָא", "נִתְגָּרְשָׁה", "כְּבַעַל", "חוֹב", "הִיא."]) ∧
    (creditor2712 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 35).take 3 = ["שֶׁלָּרִאשׁוֹנָה", "קוֹדֶמֶת", "לַשְּׁנִיָיה"]) ∧
    (creditor2712 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DivorcedWifeAsCreditor
