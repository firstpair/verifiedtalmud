import VerifiedTalmud.Catalog
/-! 3:5:1–2. The mishna denies them a claim of undisturbed possession, but a gift, a division among brothers or a convert’s property is acquired by locking, fencing or breaching. The first flag marks a partner-like relation, the second such a transfer. The Talmud reconciles Samuel’s two statements: the partner plants with permission when the other partner was there, and has no claim of possession when he was not. The flags mark a partner and the other partner’s presence. -/
namespace Talmud.PartnerWhoPlantedWithLeave
open Catalog

def paragraph1 : List String := ["משנה:", "הַשּׁוּתָפִין", "וְהָאֲרִיסִין", "וְהָאֶפִּיטְרוֹפִּין", "אֵין", "לָהֶן", "חֲזָקָה.", "אֵין", "לָאִישׁ", "חֲזָקָה", "בְּנִכְסֵי", "אִשְׁתּוֹ", "וְלֹא", "לָאִשָּׁה", "בְּנִכְסֵי", "בַעְלָהּ", "וְלֹא", "לָאָב", "בְּנִכְסֵי", "הַבֵּן", "וְלֹא", "לַבֵּן", "בְּנִכְסֵי", "הָאָב.", "בַּמֶּה", "דְבָרִים", "אֲמוּרִים", "בַּמַּחֲזִיק.", "אֲבָל", "בְּנוֹתֵן", "מַתָּנָה", "וְהָאַחִים", "שֶׁחָלְקוּ", "וְהַמַּחֲזִיק", "בְּנִכְסֵי", "הַגֵּר", "נָעַל", "גָּדַר", "וּפָרַץ", "כָּל", "שֶׁהוּא", "הֲרֵי", "זוֹ", "חֲזָקָה."]
def paragraph2 : List String := ["הלכה:", "הַשּׁוּתָפִין", "וְהָאֲרִיסִין", "כול׳.", "שׁוּתָף.", "שְׁמוּאֵל", "אָמַר.", "לֵית", "כָּן", "שׁוּתָף.", "שׁוּתָף", "אֵין", "לוֹ", "חֲזָקָה.", "לֹא", "כֵן", "אָמַר", "שְׁמוּאֵל.", "שׁוּתָף", "שֶׁיָּרַד", "וְנָטַע", "כְּנוֹטֵעַ", "בִּרְשׁוּת.", "הֵן", "דְּתֵימַר.", "שׁוּתָף", "שֶׁיָּרַד", "וְנָטַע", "כְּנוֹטֵעַ", "בִּרְשׁוּת.", "בְּאוֹתוֹ", "שֶׁעוֹמֵד", "שָׁם.", "וְהֵן", "דְּתֵימַר.", "שׁוּתָף", "אֵין", "לוֹ", "חֲזָקָה.", "בְּשֶׁאֵינוֹ", "עוֹמֵד", "שָׁם.", "מָהוּ", "מַיְיתֵי", "תְחוֹתֵיהּ.", "הָאוּמָּנִין", "וְהַגּוֹזָלִין", "אֵין", "לָהֶן", "חֲזָקָה.", "רָאָה", "עַבְדּוֹ", "אֶל", "הָאוּמָן", "וְכֵילָו", "אֶל", "הַכּוֹבֵס.", "אָמַר", "לוֹ.", "תֵּן", "לִי", "עַבְדִּי", "תֵּן", "לִי", "כֵילַיי.", "אָמַר", "לוֹ.", "אַתָּה", "נְתַתּוֹ", "לִי", "בְמַתָּנָה", "אַתָּה", "מְכַרְתּוֹ", "לִי.", "אֵינָהּ", "חֲזָקָה.", "אַתָּה", "אָמַרְתָּ", "לִי", "לְמוֹכְרוֹ", "לִי", "אַתָּה", "אָמַרְתָּ", "לִיתְנוֹ", "לִי", "מַתָּנָה.", "הֲרֵי", "זוֹ", "חֲזָקָה."]

def words : List String := paragraph1 ++ paragraph2
abbrev possession (partner giftOrDivision : Bool) : Bool := !partner || giftOrDivision
abbrev plantedWithLeave (partner otherPresent : Bool) : Bool := partner && otherPresent

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 49).take 1 = ["שְׁמוּאֵל"]) else
  false

theorem textualCase (p g : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 6 = ["הַשּׁוּתָפִין", "וְהָאֲרִיסִין", "וְהָאֶפִּיטְרוֹפִּין", "אֵין", "לָהֶן", "חֲזָקָה."]) ∧
    (possession p g = false ↔ p = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases g <;> decide

theorem consequence (p o : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 62).take 5 = ["שׁוּתָף", "שֶׁיָּרַד", "וְנָטַע", "כְּנוֹטֵעַ", "בִּרְשׁוּת."]) ∧
    (plantedWithLeave p o = true ↔ p = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases o <;> decide

end Talmud.PartnerWhoPlantedWithLeave
