import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8:6:4. The preceding discussion of Rabbi Simon bar Zavdi before Rabbi Hila distinguishes ritual moments. In the anonymous rubble case take a possible blood application before contact with impurity. That contact cannot then count as earlier. Take the digger’s contact as already present at slaughter and another participant’s disqualification strictly between slaughter and blood application. Both then precede the latter boundary. -/
namespace Talmud.CollapseAndTheTimeOfDisqualification
open Catalog

def words : List String := ["פְּעָמִים", "שֶׁהוּא", "נַעֲשֶׂה", "כְיוֹצֵא", "בָהֶם.", "פְּעָמִים", "שֶׁהֵן", "נַעֲשִׂים", "כְיוֹצֵא", "בוֹ.", "פְּעָמִים", "שֶׁהוּא", "נַעֲשֶׂה", "כְיוֹצֵא", "בָהֶם.", "בְּגַל", "אָרוֹךְ.", "אֲנִי", "אוֹמֵר.", "נִזְרַק", "עָלָיו", "הַדָּם", "עַד", "שֶׁלֹּא", "הִגִּיעַ", "לַטּוּמְאָה.", "פְּעָמִים", "שֶׁהֵן", "נַעֲשִׂין", "כְיוֹצֵא", "בוֹ.", "בְּגַל", "עָגוּל.", "אִירַע", "בָהֶן", "פְּסוּל", "בֵּין", "שְׁחִיטָה", "לִזְרִיקָה", "הֵן", "נַעֲשִׂין", "כְיוֹצֵא", "בוֹ", "בְּגַל", "עָגוּל."]

def context8s6p1 : List String := ["משנה:", "הָאוֹנֵן", "וְהַמְפַקֵּחַ", "בַּגָּל", "וְכֵן", "מִי", "שֶׁהִבְטִיחוּהוּ", "לְהוֹצִיאוֹ", "מִבֵּית", "הָאֲסוּרִין", "הַחוֹלֶה", "וְהַזָּקֵן", "שֶׁהֵן", "יְכוֹלִין", "לוֹכַל", "כַּזַּיִת", "שׁוֹחֲטִין", "עֲלֵיהֶן.", "וְעַל", "כּוּלָּן", "אֵין", "שׁוֹחֲטִין", "עֲלֵיהֶן", "בִּפְנֵי", "עַצְמָן", "שֶׁלֹּא", "יָבִיאוּהוּ", "אֶת", "הַפֶּסֶח", "לִידֵי", "פְסוּל.", "לְפִיכָךְ", "אִם", "אֵירַע", "בָּהֶן", "פְּסוּל", "פְּטוּרִין", "מִלַּעֲשׂוֹת", "פֶּסַח", "שֵׁנִי", "חוּץ", "מִן", "הַמְפַקֵּחַ", "בַּגַּל", "שֶׁהָיָה", "טָמֵא", "מִתְּחִלָתוֹ:"]
def context8s6p3 : List String := ["רִבִּי", "יוֹנָה", "וְרִבִּי", "יוֹסֵי", "תְּרֵיהוֹן", "אָמְרִין.", "בְּקַדְמִיתָא", "הֲוִינָן", "אָמְרִין.", "יִשְׂרָאֵל", "עָרֵל", "מַזִּין", "עָלָיו.", "וְלָא", "הֲוִינָן", "אָמְרִין", "כְּלוּם.", "תַּנָּא", "רִבִּי", "סִימוֹן", "בַּר", "זַבְדִּי", "קוֹמֵי", "רִבִּי", "הִילָא.", "נֶאֱמַר", "כָּאן", "וְאָז", "יִקְרַב", "לַעֲשֹׂוֹתוֹ.", "וְנֶאֱמַר", "לְהַלָּן", "אָז", "יֹאכַל", "בּוֹ.", "מַה", "אָז", "שֶׁנֶּאֱמַר", "לְהַלָּן", "עַד", "שֶׁיְּהֵא", "כָשֵׂר", "בִּשְׁעַת", "אֲכִילָה.", "אַף", "אָז", "שֶׁנֶּאֱמַר", "כָּאן", "עַד", "שֶׁיְּהֵא", "כָשֵׂר", "בִּשְׁעַת", "(אֲכִילָה)", "[שְׁחִיטָה]."]
def beforeApplication (contact application : Nat) := contact < application
def inPassage (p : Person) : Bool :=
  if p = «simon-bar-zavdi» then decide ((context8s6p3.drop 18).take 4 = ["רִבִּי", "סִימוֹן", "בַּר", "זַבְדִּי"]) else
  if p = «rabbi-ila-jerusalem» then decide ((context8s6p3.drop 23).take 2 = ["רִבִּי", "הִילָא."]) else
  false

theorem textualCase (a c : Nat) :
    (inPassage «simon-bar-zavdi» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 15).take 11 = ["בְּגַל", "אָרוֹךְ.", "אֲנִי", "אוֹמֵר.", "נִזְרַק", "עָלָיו", "הַדָּם", "עַד", "שֶׁלֹּא", "הִגִּיעַ", "לַטּוּמְאָה."]) ∧
    (((context8s6p1.drop 40).take 7 = ["חוּץ", "מִן", "הַמְפַקֵּחַ", "בַּגַּל", "שֶׁהָיָה", "טָמֵא", "מִתְּחִלָתוֹ:"] ∧ (context8s6p3.drop 51).take 3 = ["בִּשְׁעַת", "(אֲכִילָה)", "[שְׁחִיטָה]."]) ∧ (a < c → ¬ beforeApplication c a)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold beforeApplication; omega

theorem consequence (c s p a : Nat) :
    ((words.drop 31).take 8 = ["בְּגַל", "עָגוּל.", "אִירַע", "בָהֶן", "פְּסוּל", "בֵּין", "שְׁחִיטָה", "לִזְרִיקָה"]) ∧
    (((context8s6p1.drop 40).take 7 = ["חוּץ", "מִן", "הַמְפַקֵּחַ", "בַּגַּל", "שֶׁהָיָה", "טָמֵא", "מִתְּחִלָתוֹ:"]) ∧ (c ≤ s → s < p → p < a → beforeApplication c a ∧ beforeApplication p a)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold beforeApplication; omega

end Talmud.CollapseAndTheTimeOfDisqualification
