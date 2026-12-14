import VerifiedTalmud.Catalog
/-! 3:7:2–3. The flags mark a priestly offerer and a male. “Any flour offering of a Cohen shall be total”: a Cohen’s, not a Cohen’s daughter’s. Rabbi Abbahu asked about this before Rabbi Shimon ben Lakish. The flags mark a woman and her sin. If the innocent seed is desecrated, she who sinned is desecrated all the more; a Cohen who sinned is not, since a man is not desecrated elsewhere either. -/
namespace Talmud.PriestsDaughterOfferingEaten
open Catalog

def paragraph2 : List String := ["הלכה:", "בַּת", "יִשְׂרָאֵל", "שֶׁנִּישֵּׂאת", "לְכֹהֵן", "כול׳.", "מַה", "בֵין", "כֹּהֵן", "לְכֹהֶנֶת.", "מִנְחַת", "כֹּהֶנֶת", "נֶאֱכֶלֶת.", "מִנְחַת", "כֹּהֵן", "אֵינָהּ", "נֶאֱכֶלֶת.", "דִּכְתִיב.", "וְכָל", "מִנְחַת", "כֹּהֵן", "כָּלִיל", "תִּהְיֶה", "לֹא", "תֵאָכֵל.", "לֹא", "כֹהֶנֶת.", "רִבִּי", "אַבָּהוּ", "בָּעֵי", "קוֹמֵי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "וְהָא", "כְתִיב", "וְכֹהֵן", "כִּי", "יִקְנֶה", "נֶפֶשׁ", "קִנְיַין", "כַּסְפּוֹ.", "מֵעַתָּה", "כֹהֵן", "וְלֹא", "כֹהֶנֶת.", "מַאי", "כְדוֹן.", "וְהַכֹּהֵן", "הַמָּשִׁיחַ", "תַּחְתָּיו", "מִבָּנָיו.", "אֶת", "שֶׁבְּנוֹ", "עוֹמֵד", "תַּחְתָּיו.", "יָצָאת", "זוֹ", "שֶׁאֵין", "בְּנָהּ", "עוֹמֵד", "תַּחְתֶּיהָ."]
def paragraph3 : List String := ["כֹהֶנֶת", "מִתְחַלֶּלֶת.", "וְאֵין", "כֹּהֵן", "מִתְחַלֵּל.", "דִּכְתִיב", "וְלֹא", "יְחַלֵּל", "זַרְעוֹ", "בְעַמָּיו.", "אֵין", "לִי", "אֶלָּא", "זֶרַע", "שֶׁהוּא", "מִתְחַלֵּל.", "הִיא", "עַצְמָהּ", "מְנַיִין.", "וְדִין", "הוּא.", "מַה", "אִם", "הַזֶּרַע", "שֶׁלּא", "עָבַר", "עֲבֵירָה", "הֲרֵי", "הוּא", "מִתְחַלֵּל.", "הִיא", "שֶׁעָבְרָה", "עֲבֵירָה", "אֵינוֹ", "דִין", "שֶׁתִּתְחַלֵּל.", "הוּא", "עַצְמוֹ", "יוֹכִיחַ.", "שֶׁעָבַר", "עֲבֵירָה", "וְאֵינוֹ", "מִתְחַלֵּל.", "לֹא.", "אִם", "אָמַרְתָּ", "בְאִישׁ", "שֶׁאֵינוֹ", "מִתְחַלֵּל", "בְּכָל", "מָקוֹם.", "תֹּאמַר", "בְּאִשָּׁה", "שֶׁהִיא", "מִתְחַלֶּלֶת", "בְּכָל", "מָקוֹם.", "הוֹאִיל", "וְהִיא", "מִתְחַלֶּלֶת", "בְּכָל", "מָקוֹם", "דִּין", "הוּא", "שֶׁתִּתְחַלֵּל.", "מַה", "נַפְשֵׁךְ", "לוֹמַר.", "לֹא", "יָחֵל.", "לֹא", "יְחַלֵּל.", "אַף", "מִי", "שֶׁהָיָה", "כָשֵׁר", "וְנִתְחַלֵּל."]

def words : List String := paragraph2 ++ paragraph3
abbrev burned (priestly male : Bool) := priestly && male
abbrev desecrated (woman sinned : Bool) := woman && sinned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 27).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 31).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 18).take 5 = ["וְכָל", "מִנְחַת", "כֹּהֵן", "כָּלִיל", "תִּהְיֶה"]) ∧
    (burned true true = true ∧ burned p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 93).take 5 = ["הִיא", "שֶׁעָבְרָה", "עֲבֵירָה", "אֵינוֹ", "דִין"]) ∧
    (desecrated true true = true ∧ desecrated false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PriestsDaughterOfferingEaten
