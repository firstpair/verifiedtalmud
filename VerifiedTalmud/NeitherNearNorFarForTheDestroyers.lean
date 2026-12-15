import VerifiedTalmud.Catalog
/-! 9:1:28. Rebbi Aḥa (the catalog’s rav-aha, which carries the Jerusalem Talmud’s רבי אחא): they stretched out their hands against the Sanctuary; the flag says so. They repented, so neither way is open, and of them it says they will sleep an eternal sleep; the rabbis of Caesarea say the same of Nebuchadnezzar’s soldiers. -/
namespace Talmud.NeitherNearNorFarForTheDestroyers
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "אָחָא", "כִּי", "מִי", "יְחוּבָּר", "וגו׳.", "אֲפִילוּ", "אוֹתָם", "שֶׁפָּשְׁטוּ", "יְדֵיהֶם", "בִּזְבוּל", "יֵשׁ", "לָהֶם", "בִּטָּחוֹן.", "לְקָרְבָן", "אִי", "אֶיפְשַׁר", "שֶׁכְּבָר", "פָּשְׁטוּ", "יְדֵיהֶן", "בִּזְבוּל.", "לְרָחֲקָן", "אִי", "אֶיפְשַׁר", "שֶׁעָשׂוּ", "תְשׁוּבָה.", "עֲלֵיהֶן", "הוּא", "אוֹמֵר", "וְיָשְׁנוּ", "שִׁנַּת", "עוֹלָם", "וְלֹא", "יָקִיצוּ.", "רַבָּנָן", "דְּקֵיסַרִין", "אָמְרֵי", "קְטַנֵּי", "גוֹיִם", "וְחַיָּילוֹתָיו", "שֶׁל", "נְבוּכַדְנֶצַּר", "אֵין", "חַיִּין", "וְאֵין", "נִידּוֹנִין.", "עֲלֵיהֶן", "הַכָּתוּב", "אוֹמֵר", "וְיָשְׁנוּ", "שִׁנַּת", "עוֹלָם", "וגו׳."]

abbrev bringNear (stretchedHands : Bool) : Bool := !stretchedHands
abbrev keepFar (repented : Bool) : Bool := !repented

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 1).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «nebuchadnezzar» then decide ((words.drop 42).take 1 = ["נְבוּכַדְנֶצַּר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 15).take 6 = ["לְקָרְבָן", "אִי", "אֶיפְשַׁר", "שֶׁכְּבָר", "פָּשְׁטוּ", "יְדֵיהֶן"]) ∧
    (bringNear true = false ∧ bringNear a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-aha» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 22).take 4 = ["לְרָחֲקָן", "אִי", "אֶיפְשַׁר", "שֶׁעָשׂוּ"]) ∧
    (keepFar true = false ∧ (bringNear true || keepFar true) = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeitherNearNorFarForTheDestroyers
