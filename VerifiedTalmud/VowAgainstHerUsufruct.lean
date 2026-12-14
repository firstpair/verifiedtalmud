import VerifiedTalmud.Catalog
/-! 7:1:2. The flags mark a vow on his own property and a debt he owes. A man cannot vow away a debt he owes. Since he may divorce her, pay the ketuba and stop her food, her food is not treated as a debt; this follows the view that a wife’s food is not from the Torah. The flags mark the prospect of divorce and food. -/
namespace Talmud.VowAgainstHerUsufruct
open Catalog

def words : List String := ["הלכה:", "הַמַּדִּיר", "אֶת", "אִשְׁתּוֹ", "מִלֵּיהָנוֹת", "לוֹ", "כול׳.", "תַּמָּן", "תַּנִּינָן.", "הַמַּדִיר", "אֶת", "אִשְׁתּוֹ", "מִתַּשְׁמִישׁ", "הַמִּיטָּה.", "וָכָא", "אַתְּ", "מַר", "הָכֵין.", "תַּמָּן", "בְּמַדִירָהּ", "מִגּוּפוֹ.", "בְּרַם", "הָכָא", "בְמַדִירָהּ", "מִנְּכָסָיו.", "וְיֵשׁ", "אָדָם", "נוֹדֵר", "שֶׁלֹּא", "לִפְרוֹעַ", "אֶת", "חוֹבוֹ.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֶן", "חֲנִינָה.", "מִכֵּיוָן", "שֶׁהוּא", "עָתִיד", "לְגָרְשָׁהּ", "וְלִיתֵּן", "לָהּ", "כְּתוּבָּה", "וּלְמָעֵט", "מִמְּזוֹנוֹתֶיהָ", "כְּמִי", "שֶׁאֵין", "בּוֹ", "חוֹב.", "וּתְהֵא", "יוֹשֶׁבֶת", "וּמַמְתֶּנֶת.", "וְאִם", "גֵּירַשׁ", "הֲרֵי", "יָפֶה.", "וְאִם", "לָאו", "יַעֲלֶה", "לָהּ", "מְזוֹנוֹת.", "כְּמָאן", "דָּמַר.", "אֵין", "מְזוֹנוֹת", "הָאִשָּׁה", "מִדְּבַר", "תּוֹרָה.", "כְּהָדָא", "דְּתַנֵּי.", "אֵין", "בֵּית", "דִּין", "פּוֹסְקִין", "לְאִשָּׁה", "מְזוֹנוֹת", "מִדְּמֵי", "שְׁבִיעִית.", "אֲבָל", "נִיזּוֹנֶת", "הִיא", "אֶצֶל", "בַּעֲלָהּ", "בַּשְּׁבִיעִית.", "וְיַעֲשׂוּ", "אוֹתָהּ", "כְּפוֹעֵל", "שֶׁאֵינוֹ", "שָׁוֶה", "פְרוּטָה.", "הָדָא", "אָמְרָה", "שֶׁאֵין", "עוֹשִׂין", "אוֹתוֹ", "כְּפוֹעֵל", "שֶׁאֵינוֹ", "שָׁוֶה", "פְרוּטָה."]

abbrev vowBinds (ownProperty owedDebt : Bool) := ownProperty && !owedDebt
abbrev treatedAsDebt (willDivorce food : Bool) := food && !willDivorce

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 32).take 5 = ["אָמַר", "רִבִּי", "יוֹסֵי", "בֶן", "חֲנִינָה."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 25).take 6 = ["וְיֵשׁ", "אָדָם", "נוֹדֵר", "שֶׁלֹּא", "לִפְרוֹעַ", "אֶת"]) ∧
    (vowBinds true d = !d ∧ vowBinds false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 46).take 3 = ["כְּמִי", "שֶׁאֵין", "בּוֹ"]) ∧
    (treatedAsDebt true f = false ∧ treatedAsDebt false f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.VowAgainstHerUsufruct
