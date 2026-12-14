import VerifiedTalmud.Catalog
/-! 1:1:35–36. The flag marks cabbage aftergrowths. A true value means permitted. The flag records whether the Sages’ ruling could still be fulfilled. -/
namespace Talmud.AftergrowthsAndTheFence
open Catalog

def paragraph35 : List String := ["וְהֵן", "אַשְׁכַּחְנָן", "דְּרִבִּי", "שִׁמְעוֹן", "פַּלִּיג", "עַל", "רַבָּנִין", "וְלָא", "עָבַד", "עוּבְדָּא", "כְּוָותֵיהּ.", "כַּיִי", "דְּתַנִּינָן", "תַּמָּן", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "כָּל", "הַסְּפִחִין", "מוּתָּרִין", "חוּץ", "מִסְּפִיחֵי", "כְּרוּב", "שֶׁאֵין", "כְּיוֹצֵא", "בָּהֶן", "בִּירָקוֹת", "שָׂדֶה.", "וַחֲכָמִים", "אוֹמְרִים", "כָּל", "הַסְּפִחִין", "אֲסוּרִין.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחָי", "עָבַד", "עוּבְדָא", "בִשְׁמִיטְתָא", "חָמָא", "חַד", "מְלַקֵּט", "סְפִיחֵי", "שְׁבִיעִית.", "אָמַר", "לֵיהּ", "וְלֵית", "אָסוּר.", "וְלָאו", "סְפִיחֵי", "אִינּוּן.", "אָמַר", "לֵיהּ", "וְלֹא", "אַתְּ", "הוּא", "שֶׁאַתְּ", "מַתִּיר.", "אָמַר", "לֵיהּ", "וְאֵין", "חֲבֵירַי", "חוֹלְקִין", "עָלָי.", "וְקָרֵי", "עַלוֹי", "וּפוֹרֶץ", "גָּדֵר", "יִשְּׁכֶנּוּ", "נָחָשׁ.", "וְכֵן", "הֲוָת", "לֵיהּ."]
def paragraph36 : List String := ["וְרַבָּן", "גַּמְלִיאֵל", "פַּלִּיג", "עַל", "רַבָּנִן", "וְעָבַד", "עוּבְדָּא", "כְּוָותֵיהּ.", "שַׁנְיָיא", "הָכָא", "שֶׁהִיא", "לְשִׁינּוּן.", "מֵעַתָּה", "אַף", "מִשֶּׁיַּעֲלֶה", "עַמּוּד", "הַשַּׁחַר.", "וְאִית", "דְּבָעֵי", "מֵימַר", "תַּמָּן", "הָיוּ", "יְכוֹלִין", "לְקַיֵּים", "דִּבְרֵי", "חֲכָמִים.", "בְּרַם", "הָכָא", "כְּבַר", "עָבַר", "חַצּוֹת", "וְלֹא", "הָיוּ", "יְכוֹלִין", "לְקַיֵּים", "דִּבְרֵי", "חֲכָמִים", "אָמַר", "לָוֹן", "עוֹבְדִין", "עוּבְדָּא", "כְּוָּתֵיהּ."]

def words : List String := paragraph35 ++ paragraph36
abbrev shimon (cabbage : Bool) := !cabbage
abbrev sages (_cabbage : Bool) := false
abbrev actsOnOwn (canFulfilSages : Bool) := !canFulfilSages

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 34).take 3 = ["שִׁמְעוֹן", "בֶּן", "יוֹחָי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 6 = ["כָּל", "הַסְּפִחִין", "מוּתָּרִין", "חוּץ", "מִסְּפִיחֵי", "כְּרוּב"] ∧
     (words.drop 30).take 3 = ["כָּל", "הַסְּפִחִין", "אֲסוּרִין."]) ∧
    (shimon c ≠ sages c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 102).take 9 = ["כְּבַר", "עָבַר", "חַצּוֹת", "וְלֹא", "הָיוּ", "יְכוֹלִין", "לְקַיֵּים", "דִּבְרֵי", "חֲכָמִים"]) ∧
    (actsOnOwn f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.AftergrowthsAndTheFence
