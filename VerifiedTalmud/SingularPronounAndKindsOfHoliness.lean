import VerifiedTalmud.Catalog
/-! 9:1:12. Restrict the grammatical contrast to the two proposed readings of this verse. Order the explanation, transmitter and source of the supporting report. -/
namespace Talmud.SingularPronounAndKindsOfHoliness
open Catalog

def words : List String := ["חָזְרוּ", "וְשָָׁאֲלוּ", "אוֹתוֹ.", "מַהוּ", "דִּכְתִיב", "כִּי", "אֱלֹהִים", "קְדוֹשִׁים", "הוּא.", "אָמַר", "לָהֶן", "קְדוֹשִׁים", "הֵם", "אֵין", "כְּתִיב", "כַּאן", "אֶלָּא", "הוּא", "אֵל", "קַנָּא", "הוּא.", "אָמְרוּ", "לוֹ", "תַלְמִידָיו", "רִבִּי", "לְאֶילּוּ", "דָּחִיתָה", "בְּקָנֶה", "וְלָנוּ", "מַה", "אַתָּה", "מֵשִיב.", "אָמַר", "רִבִּי", "יִצְחָק", "קָדוֹשׁ", "בְּכָל", "מִינֵי", "קְדוּשׁוֹת.", "דְּאָמַר", "רִבִּי", "יוּדָן", "בְּשֵׁם", "רִבִּי", "אָחָא", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "דַּרְכּוֹ", "בִקְדוּשָָׁה.", "דִּיבּוּרוֹ", "בִקְדוּשָׁה.", "וְיִישׁוּבוֹ", "בִקְדוּשָׁה.", "חֲשִׂיפַת", "זְרוֹעוֹ", "בִקְדוּשָׁה.", "אֱלֹהִים", "נוֹרָא", "וְאַדִּיר", "בִּקְדוּשָׁה.", "דַּרְכּוֹ", "בִקְדוּשָׁה.", "אֱלֹהִים", "בַּקּוֹדֶשׁ", "דַּרְכֶּךָ.", "הִילּוּכוֹ", "בִקְדוּשָׁה.", "הֲלִיכוֹת", "אֵלִי", "מַלְכִּי", "בַקּוֹדֶשׁ.", "מוֹשָׁבוֹ", "בִקְדוּשָׁה.", "אֱלֹהִים", "יָשַׁב", "עַל", "כִּסֵּא", "קָדְשׁוֹ.", "דִּיבּוּרוֹ", "בִקְדוּשָׁה.", "אֱלֹהִים", "דִּיבֶּר.", "חֲשִׂיפַת", "זְרוֹעוֹ", "בִקְדוּשָׁה.", "חָשַׂף", "יי", "אֶת", "זְרוֹעַ", "קָדְשׁוֹ.", "נוֹרָא", "וְאַדִּיר", "בִּקְדוּשָׁה.", "מִי", "כָמוֹכָה", "נֶאְדָּר", "בַּקּוֹדֶשׁ."]

abbrev speakers := [«rabbi-yitzhak», «rabbi-yudan», «rav-aha»]
abbrev pluralReferents (pluralPronoun _manyKinds : Bool) := pluralPronoun

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 33).take 2 = ["רִבִּי", "יִצְחָק"]) else
  if p = «rabbi-yudan» then decide ((words.drop 40).take 2 = ["רִבִּי", "יוּדָן"]) else
  if p = «rav-aha» then decide ((words.drop 43).take 2 = ["רִבִּי", "אָחָא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yudan» = true ∧
     inPassage «rav-aha» = true ∧
     (words.drop 11).take 7 = ["קְדוֹשִׁים", "הֵם", "אֵין", "כְּתִיב", "כַּאן", "אֶלָּא", "הוּא"] ∧
     (words.drop 35).take 4 = ["קָדוֹשׁ", "בְּכָל", "מִינֵי", "קְדוּשׁוֹת."]) ∧
    (pluralReferents false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yudan» = true ∧
     inPassage «rav-aha» = true ∧
     (words.drop 32).take 7 = ["אָמַר", "רִבִּי", "יִצְחָק", "קָדוֹשׁ", "בְּכָל", "מִינֵי", "קְדוּשׁוֹת."] ∧
     (words.drop 39).take 6 = ["דְּאָמַר", "רִבִּי", "יוּדָן", "בְּשֵׁם", "רִבִּי", "אָחָא"]) ∧
    (speakers.drop 1 = [«rabbi-yudan», «rav-aha»] ∧ speakers.head? = some «rabbi-yitzhak» ∧ «rabbi-yudan» ≠ «rav-aha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SingularPronounAndKindsOfHoliness
