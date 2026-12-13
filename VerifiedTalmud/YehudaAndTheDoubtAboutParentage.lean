import VerifiedTalmud.Catalog
/-! 11:7:7. Rabbi Yoḥanan asks whether Rabbi Yehuda is consistent. Compare the proposed explanation by prior certainty with Rabbi Yose’s reading of the parentage verses. The two grounds diverge only for a present doubt when their respective prerequisites differ. Holding the relationship category fixed, the same requirement for both parents changes the application of this exemption precisely when the evidence changes between certainty and doubt. -/
namespace Talmud.YehudaAndTheDoubtAboutParentage
open Catalog

def words : List String := ["הִיכָּה", "שְׁנֵיהֶן", "כְּאַחַת", "קִילֵּל", "שְׁנֵיהֶן", "כְּאַחַת", "חַיָיב.", "רִבִּי", "יוּדָה", "פוֹטֵר.", "רִבִּי", "יוֹחָנָן", "בָּעֵי.", "מִחְלְפָה", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "יוּדָה.", "דִּתְנָן", "תַּמָּן.", "אָכַל", "מִזֶּה", "כְזַיִת", "וּמִזֶּה", "כְזַיִת", "סוֹפֵג", "שְׁמוֹנִים.", "רִבִּי", "יוּדָה", "אָמַר.", "אֵינוֹ", "סוֹפֵג", "אֶלָּא", "אַרְבָּעִים.", "אָמַר", "רִבִּי", "קְרוּסְפִּי.", "אֵינָהּ", "מוּחְלֶפֶת.", "תַּמָּן", "עִיקָּר", "לָאוִין", "סָפֵק", "הָיָה.", "בְּרַם", "הָכָא", "וַודַּאי", "הָיָה", "וְנִסְתַּפֵּק", "לוֹ.", "רִבִּי", "יוּדָה", "בָּעֵי.", "מֵעַתָּה", "נְבֵילָה", "שֶׁבִּיטְּלָהּ", "בִּשְׁחִיטָה.", "מֵאַחַר", "שֶׁוַודַּאי", "הָיָה", "וְנִסְתַּפֵּק", "לוֹ", "אָכַל", "מִמֶּנָּה", "יְהֵא", "פָטוּר.", "אָמַר", "רִבִּי", "יוֹסֵי.", "מוֹדֶה", "רִבִּי", "יוּדָה", "בִשְׁאָר", "כָּל", "הַסְּפֵיקוֹת", "שֶׁהוּא", "פָטוּר.", "בְּרַם", "הָכָא", "קִרְיֵי", "דָרַשׁ", "רִבִּי", "יוּדָה.", "אָבִיו", "וַודַּאי", "וְלֹא", "הַסָּפֵק.", "אִמּוֹ", "וַודַּאי", "וְלֹא", "הַסָּפֵק."]

def byHistory (initial certain : Bool) := initial && !certain
def byVerse (parent certain : Bool) := parent && !certain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["רִבִּי", "יוּדָה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 66).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (i c p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 38).take 11 = ["תַּמָּן", "עִיקָּר", "לָאוִין", "סָפֵק", "הָיָה.", "בְּרַם", "הָכָא", "וַודַּאי", "הָיָה", "וְנִסְתַּפֵּק", "לוֹ."] ∧
     (words.drop 82).take 4 = ["אָבִיו", "וַודַּאי", "וְלֹא", "הַסָּפֵק."]) ∧
    (byHistory i c ≠ byVerse p c ↔ c = false ∧ i ≠ p) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases c <;> cases p <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 82).take 8 = ["אָבִיו", "וַודַּאי", "וְלֹא", "הַסָּפֵק.", "אִמּוֹ", "וַודַּאי", "וְלֹא", "הַסָּפֵק."]) ∧
    (byVerse true a ≠ byVerse true b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.YehudaAndTheDoubtAboutParentage
