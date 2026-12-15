import VerifiedTalmud.Catalog
/-! 9:6:1–2. The first flag marks one who came to their attention, the second that they sent him away. The Elders declare that he did not come before them and was not sent away, so they bear no responsibility. The first flag marks the reading of the rabbis of the Land of Israel (about the killer), the second that the victim was escorted. The rabbis there read it about the victim: a failure exists when he left without escort. -/
namespace Talmud.ElderWhoDidNotEscortTheVictim
open Catalog

def paragraph1 : List String := ["משנה:", "זִקְנֵי", "אוֹתָהּ", "הָעִיר", "רוֹחֲצִים", "יְדֵיהֶם", "בַּמַּיִם", "בִּמְקוֹם", "עֲרִיפָתָהּ", "שֶׁלָּעֶגְלָה", "וְאוֹמְרִים", "יָדֵינוּ", "לֹא", "שָׁפְכוּ", "אֶת", "הַדָּם", "הַזֶּה", "וגו׳.", "וְכִי", "עָלָה", "עַל", "לִבֵּינוּ", "שֶׁבֵּית", "דִּין", "שׁוֹפְכֵי", "דָמִים", "הֵן.", "אֶלָּא", "שֶׁלֹּא", "בָא", "לְיָדֵינוּ", "וּפְטַרְנוּהוּ", "וְלֹא", "רְאִינוּהוּ", "וְהִנַּחְנוּהוּ.", "הַכֹּהֲנִים", "אוֹמְרִים", "כַּפֵּר", "לְעַמְּךָ", "יִשְׂרָאֵל", "אֲשֶׁר", "פָּדִיתָ", "יי", "וְלֹא", "הָיוּ", "צְרִיכִין", "לוֹמַר", "וְנִכַּפֵּר", "לָהֶם", "הַדָּם", "אֶלָּא", "רוּחַ", "הַקּוֹדֶשׁ", "מְבַשְּׂרָתָן", "אֵימָתַי", "שֶׁתַּעֲשׂוּ", "כָּכָה", "הַדָּם", "מִתְכַּפֵּר", "לָכֶם.", "נִמְצָא", "הַהוֹרֵג", "עַד", "שֶׁלֹּא", "תֵיעָרֵף", "הָעֶגְלָה", "תֵצֵא", "וְתִרְאֶה", "בָעֵדֶר.", "מִשֶּׁנֶּעֶרְפָה", "הָעֶגְלָה", "תִּיקָּבֵר", "בִּמְקוֹמָהּ", "שֶׁעַל", "סָפֵק", "בָּאָה", "מִתְּחִילָּתָהּ", "כִּיפְּרָה", "סְפֵיקָהּ", "וְהָלְכָה", "לָהּ.", "נֶעֶרְפָה", "הָעֶגְלָה", "וְאַחַר", "כָּךְ", "נִמְצָא", "הַהוֹרֵג", "הֲרֵי", "זֶה", "יֵיהָרֵג."]
def paragraph2 : List String := ["הלכה:", "רַבָּנִין", "דְּהָכָא", "פָּתְרִין", "קִרְיָיה", "בָּהוֹרֵג.", "וְרַבָּנִין", "דְּתַמָּן", "פָּתְרִין", "קִרְיָיה", "בַּנֶּהֱרַג.", "רַבָּנִין", "דְּהָכָא", "פָּתְרִין", "קִרְיָיא", "בָּהוֹרֵג.", "שֶׁלֹּא", "בָא", "עַל", "יָדֵינוּ", "וּפֻטַרְנוּהוּ.", "וְלֹא", "הָרַגְנוּהוּ.", "וְלֹא", "רְאִינוּהוּ", "וְהִנַּחְנוּהוּ.", "וְעִימְעַמְנוּ", "עַל", "דִּינוֹ.", "וְרַבָּנִין", "דְּתַמָּן", "פָּתְרִין", "קִרְיָיא", "בַּנֶּהֱרַג.", "לֹא", "בָא", "עַל", "יָדֵינוּ", "וּפְטַרְנוּהוּ.", "בְּלֹא", "הַלְוָיָיה.", "וְלֹא", "רְאִינוּהוּ", "וְהִנַּחְנוּהוּ.", "בְּלֹא", "פַרְנָסָה."]

def words : List String := paragraph1 ++ paragraph2
abbrev elderResponsible (cameToUs sentAway : Bool) : Bool := cameToUs && sentAway
abbrev omission (rabbisHere escorted : Bool) : Bool := if rabbisHere then true else !escorted

theorem textualCase (s : Bool) :
    ((words.drop 28).take 4 = ["שֶׁלֹּא", "בָא", "לְיָדֵינוּ", "וּפְטַרְנוּהוּ"]) ∧
    (elderResponsible false s = false ∧ elderResponsible true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e : Bool) :
    ((words.drop 119).take 4 = ["וְרַבָּנִין", "דְּתַמָּן", "פָּתְרִין", "קִרְיָיא"]) ∧
    (omission false e = !e ∧ omission true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ElderWhoDidNotEscortTheVictim
