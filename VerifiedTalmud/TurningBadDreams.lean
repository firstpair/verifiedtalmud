import VerifiedTalmud.Catalog
/-! 5:1:16. 1 means “let it be fulfilled”, 2 “turn it to good”, as the bitter waters and the waters of Jericho through Elisha and the curse of Balaam were turned. Rebbi Tanḥum bi Rebbi Ḥiyya is the catalog’s Rabbi Tanchum b. Chiya. The prayer covers both alike. -/
namespace Talmud.TurningBadDreams
open Catalog

def words : List String := ["רִבִּי", "יוֹנָה", "בְשֵׁם", "רִבִּי", "תַּנְחוּם", "בֵּי", "רִבִּי", "חִיָיא", "זֶה", "שֶׁהוּא", "רוֹאֶה", "חֲלוֹם", "קָשֶׁה", "צָרִיךְ", "לוֹמַר", "יְהִי", "רָצוֹן", "מִלְּפָנֶיךָ", "יי", "אֱלֹהַי", "וֵאלֹהֵי", "אֲבוֹתַי", "שֶׁיְּהוּ", "כָּל", "חֲלוֹמֹתַי", "שֶׁחָלַמְתִּי", "בֵּין", "בַּלַּיְלָה", "הַזֶּה", "בֵּין", "בִּשְׁאָר", "הַלֵּילוֹת", "בֵּין", "שָׁחָלַמְתִּי", "אֲנִי", "וּבֵין", "שֶׁחָ‍לְמוּ", "לִי", "אֲחֵרִים.", "אִם", "טוֹבִים", "הֵם", "יִתְקַיְימוּ", "עָלַי", "לְשָׂשׂוֹן", "וּלְשִׂמְחָה", "לִבְרָכָה", "וּלְחַיִּים.", "וְאִם", "לְדָבָר", "אַחֵר", "כְּשֵׁם", "שֶׁהָפַכְתָּ", "אֶת", "מֵי", "הַמָּרָה", "לִמְתִיקָה", "וּמֵי", "יְרִיחוֹ", "עַל", "יְדֵי", "אֱלִישָׁע", "לִמְתִיקָה.", "וְאֶת", "קִלְלַת", "בֶּן", "בְּעוֹר", "לִבְרָכָה", "כֵּן", "תַּהֲפוֹךְ", "אֶת", "כָּל", "חֲלוֹמוֹת", "הַקָּשִין.", "וּמַה", "שֶׁחָ‍לְמוּ", "לִי", "אֲחֵרִים", "לְטוֹבָה", "לִבְרָכָה", "וְלִרְפוּאָה", "וּלְחַיִּים", "לְשִׂמְחָה", "וּלְשָׂשוֹן", "וּלְשָׁלוֹם.", "הָפַכְתָּ", "מִסְפְּדִי", "לְמָחוֹל", "לִי", "פִּיתַּחְתָּ", "שַׂקִּי", "וַתְּאַזְּרֵינִי", "שִׂמְחָה.", "לְמַעַן", "יְזַמֶּרְךָ", "כָּבוֹד", "וְלֹא", "יִדּוֹם", "יי", "אֱלֹהַי", "לְעוֹלָם", "אוֹדֶךָּ.", "וְלֹא", "אָבָה", "יי", "אֱלֹהֶיךָ", "לִשְׁמוֹעַ", "אֶל", "בִּלְעָם", "וַיַּהֲפוֹךְ", "יי", "אֱלֹהֶיךָ", "לְךָ", "אֶת", "הַקְּלָלָה", "לִבְרָכָה", "כִּי", "אֲהֵבְךָ", "יי", "אֱלֹהֶיךָ.", "אָז", "תִּשְׂמַח", "בְּתוּלָה", "בְמָחוֹל", "וּבֲחוּרִים", "וּזְקֵנִים", "יַחְדָּיו", "וְהָפַכְתִּי", "אֶבְלָם", "לְשָׂשׂוֹן", "וְנִיחַמְתִּים", "וְשִׂימַּחְתִּים", "מִיגוֹנָם."]

abbrev prayerAsks (good ownDream : Bool) : Nat := if good then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 0).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-tanchum-b-chiya» then decide ((words.drop 3).take 5 = ["רִבִּי", "תַּנְחוּם", "בֵּי", "רִבִּי", "חִיָיא"]) else
  if p = «elisha» then decide ((words.drop 61).take 1 = ["אֱלִישָׁע"]) else
  if p = «balaam» then decide ((words.drop 108).take 1 = ["בִּלְעָם"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-tanchum-b-chiya» = true ∧
     inPassage «elisha» = true ∧
     inPassage «balaam» = true ∧
     (words.drop 39).take 5 = ["אִם", "טוֹבִים", "הֵם", "יִתְקַיְימוּ", "עָלַי"]) ∧
    (prayerAsks true true = 1 ∧ prayerAsks false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-tanchum-b-chiya» = true ∧
     inPassage «elisha» = true ∧
     inPassage «balaam» = true ∧
     (words.drop 26).take 6 = ["בֵּין", "בַּלַּיְלָה", "הַזֶּה", "בֵּין", "בִּשְׁאָר", "הַלֵּילוֹת"]) ∧
    (prayerAsks a b = prayerAsks a (!b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TurningBadDreams
