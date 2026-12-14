import VerifiedTalmud.Catalog
/-! 9:7:4–5. A true flag marks the intervention of the holy spirit, which promised him the covenant of priesthood. A true flag marks a verse that says “shall die” in the other form, the one Rabbi Akiva uses. The Rabbis prefer the verse with the identical form. -/
namespace Talmud.ZealotsAndPinchas
open Catalog

def paragraph4 : List String := ["הַבּוֹעֵל", "אֲרַמִּית.", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל.", "זֶה", "שֶׁהוּא", "נוֹשֵׂא", "גוֹיָה", "וּמוֹלִיד", "בָּנִים", "וּמַעֲמִיד", "אוֹיְבִים", "מִמֶּנָּה", "לַמָּקוֹם.", "כְּתִיב", "וַיַּרְא", "פִּינְחָס", "בֶּן", "אֶלְעָזָר", "בֶּן", "אַהֲרֹן", "הַכֹּהֵן.", "מָה", "רָאָה.", "רָאָה", "אֶת", "הַמַּעֲשֶׂה", "וְנִזְכַּר", "לַהֲלָכָה", "הַבּוֹעֵל", "אֲרַמִּית", "הַקַּנָּאִים", "פּוֹגְעִין", "בָּהֶן.", "תַּנֵּי.", "שֶׁלֹּא", "כִרְצוֹן", "חֲכָמִים.", "וּפִינְחָס", "שֶׁלֹּא", "כִרְצוֹן", "חֲכָמִים.", "אָמַר", "רִבִּי", "יוּדָה", "בַּר", "פָּזִי.", "בִּיקְשׁוּ", "לְנַדּוֹתוֹ", "אִילוּלֵי", "שֶׁקָּפְצָה", "עָלָיו", "רוּחַ", "הַקּוֹדֶשׁ", "וְאָמְרָה", "וְהָיְתָה", "לּוֹ", "וּלְזַרְעוֹ", "אַחֲרָיו", "בְּרִית", "כְּהוּנַּת", "עוֹלָם", "וגו׳."]
def paragraph5 : List String := ["מַה", "טַעֲמֵיהּ", "דְּרִבִּי", "עֲקִיבָה.", "נֶאֱמַר", "כָּאן", "מוֹת", "יוּמַת", "וְנֶאֱמַר", "לְהַלָּן", "כֹּל", "הַקָּרֵב", "הַקָּרֵב", "אֶל", "מִשְׁכַּן", "יְי", "יָמוּת", "וגו׳.", "מַה", "טַעֲמוֹן", "דְּרַבָּנִין.", "נֶאֱמַר", "כָּאן", "מוֹת", "יוּמַת", "וְנֶאֱמַר", "לְהַלָּן", "וְהַזָּר", "הַקָּרֵב", "יוּמָת.", "מוּטָּב", "שֶׁיְלַמֵּד", "יוּמַת", "מִיּוּמָת", "וְאַל", "יְלַמֵּד", "יוּמָת", "מִיָּמוּת."]

def words : List String := paragraph4 ++ paragraph5
abbrev banned (spiritIntervened : Bool) := !spiritIntervened
abbrev sameForm (fromYamut : Bool) := !fromYamut

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 3 = ["תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל."]) else
  if p = «pinchas» then decide ((words.drop 17).take 2 = ["פִּינְחָס", "בֶּן"]) else
  if p = «elazar» then decide ((words.drop 19).take 1 = ["אֶלְעָזָר"]) else
  if p = «aaron» then decide ((words.drop 21).take 1 = ["אַהֲרֹן"]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 45).take 3 = ["יוּדָה", "בַּר", "פָּזִי."]) else
  if p = «rabbi-akiva» then decide ((words.drop 66).take 2 = ["דְּרִבִּי", "עֲקִיבָה."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «pinchas» = true ∧
     inPassage «elazar» = true ∧
     inPassage «aaron» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 48).take 7 = ["בִּיקְשׁוּ", "לְנַדּוֹתוֹ", "אִילוּלֵי", "שֶׁקָּפְצָה", "עָלָיו", "רוּחַ", "הַקּוֹדֶשׁ"]) ∧
    (banned s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «pinchas» = true ∧
     inPassage «elazar» = true ∧
     inPassage «aaron» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 94).take 4 = ["מוּטָּב", "שֶׁיְלַמֵּד", "יוּמַת", "מִיּוּמָת"]) ∧
    (sameForm f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ZealotsAndPinchas
