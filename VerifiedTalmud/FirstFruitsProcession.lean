import VerifiedTalmud.Catalog
/-! 3:2:1–2, 3:2:4. Yehoyariv names the example of a priestly division with associated villages. Rebbi Ḥalaphta ben Shaul explains the concern with covered space. Moving the assembly indoors would lose the second condition. Encode Psalm 122 verses 1 and 2 and Psalm 150 verses 1 and 6 as ten times the psalm plus the verse. The move from Jerusalem to the Temple Mount changes the psalm, the other two transitions stay within one. -/
namespace Talmud.FirstFruitsProcession
open Catalog

def paragraph1 : List String := ["משנה:", "כֵּיצַד", "מַעֲלִין", "אֶת", "הַבִּיכּוּרִים.", "כָּל", "הָעֲיָרוֹת", "שֶׁבַּמַּעֲמָד", "מִתְכַּנְּסוֹת", "לְעִירוֹ", "שֶׁלַּמַּעֲמָד", "וְלָנִין", "בִּרְחוֹבָהּ", "שֶׁלָּעִיר", "וְלֹא", "הָיוּ", "נִכְנָסִין", "לַבָּתִּים", "וְלַמַּשְׁכִּים", "הָיָה", "הַמְמוּנֶּה", "אוֹמֵר", "לָהֶם", "קוּמוּ", "וְנַעֲלֶה", "צִיּוֹן", "אֶל", "בֵּית", "יי", "אֱלֹהֵינוּ."]
def paragraph2 : List String := ["הלכה:", "כְּגוֹן", "יְהוֹיָרִיב", "וּמַכִּירָיו."]
def paragraph4 : List String := ["בַּדֶּרֶךְ", "הָיוּ", "אוֹמְרִים", "שָׂמַחְתִּי", "בְּאוֹמְרִים", "לִי", "בֵּית", "יי", "נֵלֵךְ.", "בִּרוּשָׁלֵם", "הָיוּ", "אוֹמְרִים", "עוֹמְדוֹת", "הָיוּ", "רַגְלֵינוּ", "בִּשְׁעָרַיִיךְ", "יְרוּשָׁלֵם.", "בְּהַר", "הַבָּיִת", "הָיוּ", "אוֹמְרִים", "הַלְלוּ", "יָ׳הּ", "הַלְלוּ", "אֵל", "בְּקָדְשׁוֹ", "כול׳.", "בָּעֲזָרָה", "הָיוּ", "אוֹמְרִים", "כָּל", "הַנְּשָׁמָה", "תְהַלֵּל", "יָ׳הּ", "הַלְלוּ", "יָ׳הּ."]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph4
def context3s2p2 : List String := ["הלכה:", "כְּגוֹן", "יְהוֹיָרִיב", "וּמַכִּירָיו."]
def context3s2p3 : List String := ["וְיָלִינוּ", "בְּבֵית", "הַכְּנֶסֶת.", "תַּנָּא", "רִבִּי", "חֲלַפְתָּא", "בֶּן", "שָׁאוּל", "מִפְּנֵי", "אוֹהֶל", "טוּמְאָה."]
inductive Stop where
  | road | city | mount | court
  deriving DecidableEq
def verse : Stop → Nat
 | .road => 1221
 | .city => 1222
 | .mount => 1501
 | .court => 1506
def lodge (gathered outdoors : Bool) := gathered && outdoors
def inPassage (p : Person) : Bool :=
  if p = «yehoyariv» then decide ((context3s2p2.drop 2).take 2 = ["יְהוֹיָרִיב", "וּמַכִּירָיו."]) else
  if p = «rebbi-halaphta-b-shal» then decide ((context3s2p3.drop 4).take 4 = ["רִבִּי", "חֲלַפְתָּא", "בֶּן", "שָׁאוּל"]) else
  false

theorem square (assembled : Bool) :
    (inPassage «yehoyariv» = true ∧
     inPassage «rebbi-halaphta-b-shal» = true ∧
     (words.drop 11).take 7 = ["וְלָנִין", "בִּרְחוֹבָהּ", "שֶׁלָּעִיר", "וְלֹא", "הָיוּ", "נִכְנָסִין", "לַבָּתִּים"] ∧
     (words.drop 32).take 2 = ["יְהוֹיָרִיב", "וּמַכִּירָיו."]) ∧
    (lodge assembled true = assembled ∧ lodge assembled false = false) := by
  refine ⟨by decide, ?_⟩
  cases assembled <;> decide

theorem verses  :
    ((words.drop 34).take 4 = ["בַּדֶּרֶךְ", "הָיוּ", "אוֹמְרִים", "שָׂמַחְתִּי"] ∧
     (words.drop 61).take 5 = ["בָּעֲזָרָה", "הָיוּ", "אוֹמְרִים", "כָּל", "הַנְּשָׁמָה"]) ∧
    (verse .road / 10 = verse .city / 10 ∧ verse .city / 10 ≠ verse .mount / 10 ∧ verse .mount / 10 = verse .court / 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstFruitsProcession
