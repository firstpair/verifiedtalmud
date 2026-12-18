import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 4:5:17. Code the women’s court as one, the court of Israel as two and the priests’ court as three. The answer is neither of the two he proposed. The victim held three offices, priest, prophet and judge; innocent blood was shed; the courtyard was defiled; and the day was both Sabbath and Day of Atonement. -/
namespace Talmud.BloodOnTheBareRock
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "שְׁמוֹנִים", "אֶלֶף", "פִּירְחֵי", "כְהוּנָּה", "נֶהֶרְגּוּ", "עַל", "דָּמוֹ", "שֶׁלְזְכַרְיָה.", "רִבִּי", "יוּדָן", "שָׁאַל", "לְרִבִּי", "אָחָא.", "אֵיכָן", "הָרְגוּ", "אֶת", "זְכַרְיָה.", "בְּעֶזְרַת", "הַנָּשִׁים", "אוֹ", "בְעֶזְרַת", "יִשְׂרָאֵל.", "אָמַר", "לוֹ.", "לֹא", "בְעֶזְרַת", "יִשְׂרָאֵל", "וְלֹא", "בְעֶזְרַת", "הַנָּשִׁים", "אֶלָּא", "בְעֶזְרַת", "הַכֹּהֲנִים.", "וְלֹא", "נָהֲגוּ", "בְדָמוֹ", "לֹא", "כְדַם", "הָאַיִל", "וְלֹא", "כְדַם", "הַצְּבִי.", "תַּמָּן", "כְּתִיב", "וְשָׁפַךְ", "אֶת", "דָּמוֹ", "וְכִסָּהוּ", "בֶּעָפָר.", "בִּרַם", "הָכָא", "כִּי", "דָמָהּ", "בְּתוֹכָהּ", "הָיָה", "עַל", "צְחִיחַ", "סֶלַע", "שָׂמָתְהוּ", "כָּל", "כָּךְ", "לָמָּה.", "לְהַעֲלוֹת", "חֵימָה", "וְלִנְקוֹם", "נָקָם", "נָתַתִּי", "אֶת", "דָּמָהּ", "עַל", "צְחִיחַ", "סָלַע", "בְּלִי", "הִכָּסוֹת.", "שֶׁבַע", "עֲבֵירוֹת", "עָבְרוּ", "יִשְׂרָאֵל", "בִּאוֹתוֹ", "הַיּוֹם.", "הָרְגוּ", "כֹהֵן", "וְנָבִיא", "וְדַיָין.", "וְשָׁפְכוּ", "דַם", "נָקִי.", "וְטְימְּאוּ", "אֶת", "הָעֲזָרָה.", "וְשַׁבָּת", "וְיוֹם", "הַכִּיפּוּרִים", "הָיָה.", "וְכֵיוָן", "שֶׁעָלָה", "נְבוּזַרְאַדָּן", "לְכָאן", "רָאָה", "אֶת", "הַדָּם", "תּוֹסֵס.", "אָמַר", "לָהֶן.", "מַה", "טִיבוֹ", "שֶׁלָּזֶה.", "אָמְרוּ", "לֹו.", "דַּם", "פָּרִים", "וּכְבָשִׂים", "וְאֵילִים", "שֶׁהָיִינוּ", "מַקְרִיבִין", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ.", "מִיַּד", "הֵבִיא", "פָּרִים", "וְאֵילִים", "וּכְבָשִׂים", "וּשְׁחָטָן", "עָלָיו", "(וְאַדַּיִין)", "[ןָעַדַּיִין]", "הַדָּם", "תּוֹסֵס.", "וְכִיוָן", "שֶׁלֹּא", "הוֹדוּ", "לוֹ", "תְּלָיָין", "בְּגַרְדּוֹן.", "אָמְרוּ.", "הוֹאִיל", "וְהַקָּדוֹשׁ", "בָּרוךְ", "הוּא", "רוֹצֶה", "לִתְבוֹעַ", "דָמוֹ", "מִּיָּדֵינוּ.", "אָמְרוּ", "לוֹ.", "דַּם", "כֹּהֵן", "וְנָבִיא", "וְדַיָין", "הוּא", "שֵׁהָיָה", "מִתְנַבֵּא", "עָלֵינוּ", "[כָּל", "מַה", "שֶׁאַתָּה", "עוֹשֶׂה", "לָנוּ].", "וְעָמַדְנוּ", "עָלָיו", "וְהָרַגְנוּהוּ.", "מִיַּד", "הֵבִיא", "שְׁמוֹנִים", "אֶלֶף", "פִּירְחֵי", "כְהוּנָּה", "וּשְׁחָטָן", "עָלָיו.", "וְאַדַּיִין", "הַדָּם", "תּוֹסֵס.", "בְּהַהִיא", "שַׁעְתָּא", "נְזַף", "בֵּיהּ.", "אֲמַר", "לֵיהּ.", "מַה", "אַתְּ", "בָּעֵי", "נוֹבַד", "כָּל", "אוּמָּתָךְ", "עֲלָךְ.", "מִיַּד", "נִתְמַלֵּא", "הַקָּדוֹשׁ", "בָּרוךְ", "הוּא", "רַחֲמִים", "וְאָמַר.", "מַה", "אִם", "זֶה", "שֶׁהוּא", "בָשָׂר", "וָדָם", "וְאַכְָזָרִי", "נִתְמַלֵּא", "רַחֲמִים", "עַל", "בָּנַיי.", "אָנִי", "שֶׁכָּתוּב", "בִּי", "כִּי", "אֵל", "רַחוּם", "יי", "אֱלֹהֶיךָ", "לֹא", "יַרְפְּךָ", "וְלֹא", "יַשְׁחִיתֶךָ", "וְלֹא", "יִשְׁכַּח", "אֶת", "בְּרִית", "אֲבוֹתֶיךָ.", "עַל", "אַחַת", "כַּמָּה", "וְכַמָּה.", "מִיַּד", "רָמַז", "לַדָּם", "וְנִבִלַע", "בִּמְקוֹמוֹ."]

abbrev proposedCourts : List Nat := [1, 2]
abbrev answeredCourt : Nat := 3
abbrev offenses (victimOffices blood courtyard days : Nat) : Nat := victimOffices + blood + courtyard + days
abbrev slain (thousands : Nat) : Nat := thousands * 1000

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yudan» then decide ((words.drop 11).take 3 = ["רִבִּי", "יוּדָן", "שָׁאַל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «zechariah-son-of-jehoiada» then decide ((words.drop 18).take 2 = ["אֶת", "זְכַרְיָה."]) else
  if p = «rav-aha» then decide ((words.drop 14).take 2 = ["לְרִבִּי", "אָחָא."]) else
  if p = «nebuzaradan» then decide ((words.drop 99).take 1 = ["נְבוּזַרְאַדָּן"]) else
  if p = «ezekiel» then decide ((words.drop 58).take 4 = ["עַל", "צְחִיחַ", "סֶלַע", "שָׂמָתְהוּ"]) else
  false

theorem textualCase  :
    (participant «zechariah-son-of-jehoiada» = true ∧
     participant «rav-aha» = true ∧
     participant «nebuzaradan» = true ∧
     participant «ezekiel» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yudan» = true ∧
     (words.drop 27).take 9 = ["לֹא", "בְעֶזְרַת", "יִשְׂרָאֵל", "וְלֹא", "בְעֶזְרַת", "הַנָּשִׁים", "אֶלָּא", "בְעֶזְרַת", "הַכֹּהֲנִים."]) ∧
    (answeredCourt ∉ proposedCourts ∧ proposedCourts.length = 2 ∧ answeredCourt = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «zechariah-son-of-jehoiada» = true ∧
     participant «rav-aha» = true ∧
     participant «nebuzaradan» = true ∧
     participant «ezekiel» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yudan» = true ∧
     (words.drop 3).take 5 = ["שְׁמוֹנִים", "אֶלֶף", "פִּירְחֵי", "כְהוּנָּה", "נֶהֶרְגּוּ"] ∧
     (words.drop 77).take 6 = ["שֶׁבַע", "עֲבֵירוֹת", "עָבְרוּ", "יִשְׂרָאֵל", "בִּאוֹתוֹ", "הַיּוֹם."]) ∧
    (slain 80 = 80000 ∧ offenses 3 1 1 2 = 7)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodOnTheBareRock
