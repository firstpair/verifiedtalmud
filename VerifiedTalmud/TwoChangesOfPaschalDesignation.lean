import VerifiedTalmud.Catalog
/-! 9:7:1. The Mishnah lists two cases that graze before sale. Compare the later alternatives about a sale before Passover for a case to which that dispute applies. Hold the earlier and later settings apart. The first case directs value to freewill offerings after a sale. The second starts with a designated animal whose owner dies. In this latter case compare only the two stated intentions for offering it. -/
namespace Talmud.TwoChangesOfPaschalDesignation
open Catalog

def words : List String := ["משנה:", "הַמַּפְרִישׁ", "נְקֵיבָה", "לְפִסְחוֹ", "אוֹ", "זָכָר", "בֶּן", "שְׁתֵּי", "שָׁנִים", "יִרְעֶה", "עַד", "שֶׁיִּסְתָּאֵב", "וְיִמָּכֵר", "וְיִפְּלוּ", "דָמָיו", "לִנְדָבָה.", "הַמַּפְרִישׁ", "פִּסְחוֹ", "וָמֵת", "לֹא", "יְבִיאֶנּוּ", "בְנוֹ", "אַחֲרָיו", "לְשֵׁם", "פֶּסַח", "אֶלָּא", "לְשֵׁם", "שְׁלָמִים:"]
def context9s7p2 : List String := ["הלכה:", "מַתְנִיתָא", "לְאַחַר", "כַּפָּרָה.", "וּכְרִבִּי", "שִׁמְעוֹן.", "דְּתַנֵּי.", "קוֹדֶם", "לַפֶּסַח", "תְּהֵא", "רוֹעָה", "עַד", "שֶׁתִּסְתָּאֵב", "וְתִימָּכֵר", "וְיָבִיא", "בְדָמֶיהָ", "פֶסַח.", "לְאַחַר", "הַפֶּסַח", "תָּבוֹא", "שְׁלָמִים.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "קוֹדֶם", "לַפֶּסַח", "תִּימָּכֵר", "שֶׁלֹּא", "בְמוּם.", "לְאַחַר", "הַפֶּסַח", "תָּבוֹא", "שְׁלָמִים.", "לָא", "כֵן", "סָבְרִנָן", "מֵימַר.", "כָּל", "שֶׁנִּרְאֶה", "לְקָרֵב", "בַּפֶּסַח", "אֵין", "גּוּפוֹ", "קָרֵב", "שְׁלָמִים.", "פָּתַר", "לָהּ", "בְּשֶׁהִפְרִישׁ", "מָעוֹת."]


def waitForBlemish (female secondYear : Bool) := female || secondYear
def beforeFestival (shimon blemished : Bool) := shimon || blemished
def sonsUse (paschal : Bool) := !paschal

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context9s7p2.drop 21).take 3 = ["רִבִּי", "שִׁמְעוֹן", "אוֹמֵר."]) else
  false

theorem saleCondition (b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context9s7p2.drop 24).take 9 = ["קוֹדֶם", "לַפֶּסַח", "תִּימָּכֵר", "שֶׁלֹּא", "בְמוּם.", "לְאַחַר", "הַפֶּסַח", "תָּבוֹא", "שְׁלָמִים."] ∧
     (words.drop 1).take 15 = ["הַמַּפְרִישׁ", "נְקֵיבָה", "לְפִסְחוֹ", "אוֹ", "זָכָר", "בֶּן", "שְׁתֵּי", "שָׁנִים", "יִרְעֶה", "עַד", "שֶׁיִּסְתָּאֵב", "וְיִמָּכֵר", "וְיִפְּלוּ", "דָמָיו", "לִנְדָבָה."]) ∧
    (waitForBlemish true false = waitForBlemish false true ∧ (beforeFestival true b ≠ beforeFestival false b ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem afterDeath (p : Bool) :
    ((words.drop 16).take 12 = ["הַמַּפְרִישׁ", "פִּסְחוֹ", "וָמֵת", "לֹא", "יְבִיאֶנּוּ", "בְנוֹ", "אַחֲרָיו", "לְשֵׁם", "פֶּסַח", "אֶלָּא", "לְשֵׁם", "שְׁלָמִים:"]) ∧
    (sonsUse true ≠ sonsUse false ∧ (sonsUse p = true ↔ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoChangesOfPaschalDesignation
