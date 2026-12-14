import VerifiedTalmud.Catalog
/-! 5:4:5–7. A priest who stays in the synagogue without lifting his hands transgresses; one who is outside does not. Rabbi Elazar is taken as ben Pedat and Rabbi Tanḥuma son of Rabbi Ḥiyya as the catalog’s Rabbi Tanḥum bar Ḥiyya. Rabbi Aḥa and Abaye son of Rabbi Binyamin are not linked. Those behind the priests are excluded; those in front, as Rabbi Ḥiyya bar Abba says, and those at the sides are included. -/
namespace Talmud.PriestWhoDoesNotLiftHisHands
open Catalog

def paragraph5 : List String := ["רִבִּי", "יוּדָה", "בֶּן", "פָּזִי", "בְשֵׁם", "רִבִּי", "אֶלְעָזָר", "כָּל", "כֹּהֵן", "שֶׁהוּא", "עוֹמֵד", "בְּבֵית", "הַכְּנֶסֶת", "וְאֵינוֹ", "נוֹשֵׂא", "אֶת", "כַּפָּיו", "עוֹבֵר", "בַּעֲשֵׂה.", "רִבִּי", "יוּדָה", "בֶּן", "פָּזִי", "כַּד", "הֲוָה", "תָּשִׁישׁ", "הֲוָה", "חֲזִיק", "רֵישֵׁיהּ", "וְקָאִים", "לֵיהּ", "אֲחוֹרֵי", "עֲמוּדָא.", "רִבִּי", "אֶלְעָזָר", "נְפִיק", "לֵיהּ", "לִבְרָא."]
def paragraph6 : List String := ["רִבִּי", "אָחָא", "רִבִּי", "תַנְחוּמָא", "בֵּרִבִּי", "חִיָיא", "בְּשֵׁם", "רִבִּי", "שִׂמְלַאי", "עִיר", "שֶׁכּוּלָּהּ", "כֹהֲנִים", "נוֹשְׂאִין", "אֶת", "כַּפֵּיהֶן.", "לְמִי", "הֵן", "מְבָ‍רְכִין", "לַאֲחֵיהֶן", "שֶׁבְּצָפוֹן", "לַאֲחֵיהֶם", "שֶׁבְּדָרוֹם", "לַאֲחֵיהֶם", "שֶׁבְּמִזְרָח", "לַאֲחֵיהֶם", "שֶׁבְּמַעֲרָב.", "וּמִי", "עוֹנֶה", "אַחֲרֵיהֶן", "אָמֵן", "הַנָּשִׁים", "וְהַטַּף."]
def paragraph7 : List String := ["תַּנָּא", "אַבַּיי", "בֵּי", "רִבִּי", "בִּנְיָמִן", "הָעוֹמְדִים", "לַאֲחוֹרֵי", "הַכֹּהֲנִים", "אֵינָן", "בִּכְלַל", "בְּרָכָה.", "הָעוֹמְדִין", "לִפְנֵי", "הַכֹּהֲנִים", "אָמַר", "רִבִּי", "חִיָיא", "בַּר", "וָוא", "אֲפִילוּ", "חוֹמָה", "שֶׁל", "בַּרְזֶל", "הַבְּרָכָה", "מַפְסֶקֶתָהּ.", "הָעוֹמְדִין", "מִן", "הַצְּדָדִין", "נִשְׁמְעִינָהּ", "מִן", "הֲדָא", "נִתְכַּוֵון", "לְהַזּוֹת", "לְפָנָיו", "וְהִזָּה", "לְאַחֲרָיו.", "לְאַחֲרָיו", "וְהִזָּה", "לְפָנָיו", "הַזִּיָיתוֹ", "פְּסוּלָה.", "לְפָנָיו", "וְהִזָּה", "עַל", "הַצְּדָדִין", "שֶׁלְּפָנָיו", "הַזִּיָיתוֹ", "כְּשֵׁירָה.", "הֲדָא", "אָ‍מְרָה", "אַף", "הָעוֹמְדִין", "מִן", "הַצְּדָדִין", "בִּכְלָל", "בְּרָכָה", "הֵן."]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev transgresses (inSynagogue lifts : Bool) : Bool := inSynagogue && !lifts
abbrev inBlessing (behind front side : Bool) : Bool := !behind && (front || side)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 0).take 5 = ["רִבִּי", "יוּדָה", "בֶּן", "פָּזִי", "בְשֵׁם"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 4).take 4 = ["בְשֵׁם", "רִבִּי", "אֶלְעָזָר", "כָּל"]) else
  if p = «rabbi-tanchum-b-chiya» then decide ((words.drop 40).take 4 = ["רִבִּי", "תַנְחוּמָא", "בֵּרִבִּי", "חִיָיא"]) else
  if p = «rabbi-simlai» then decide ((words.drop 44).take 3 = ["בְּשֵׁם", "רִבִּי", "שִׂמְלַאי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 85).take 4 = ["רִבִּי", "חִיָיא", "בַּר", "וָוא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-tanchum-b-chiya» = true ∧
     inPassage «rabbi-simlai» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 7).take 12 = ["כָּל", "כֹּהֵן", "שֶׁהוּא", "עוֹמֵד", "בְּבֵית", "הַכְּנֶסֶת", "וְאֵינוֹ", "נוֹשֵׂא", "אֶת", "כַּפָּיו", "עוֹבֵר", "בַּעֲשֵׂה."] ∧
     (words.drop 33).take 5 = ["רִבִּי", "אֶלְעָזָר", "נְפִיק", "לֵיהּ", "לִבְרָא."]) ∧
    (transgresses true false = true ∧ transgresses false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-tanchum-b-chiya» = true ∧
     inPassage «rabbi-simlai» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 75).take 6 = ["הָעוֹמְדִים", "לַאֲחוֹרֵי", "הַכֹּהֲנִים", "אֵינָן", "בִּכְלַל", "בְּרָכָה."] ∧
     (words.drop 120).take 7 = ["אַף", "הָעוֹמְדִין", "מִן", "הַצְּדָדִין", "בִּכְלָל", "בְּרָכָה", "הֵן."]) ∧
    (inBlessing true false false = false ∧ inBlessing false true false = true ∧ inBlessing false false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestWhoDoesNotLiftHisHands
