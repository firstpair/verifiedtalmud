import VerifiedTalmud.Catalog
/-! 6:6:2. Fix the penalty and the affront to the divine principle as both present in the source case. Either analogy reaches it, but they part company when the second feature is absent. Hold the other qualifications fixed. Compare the common penalty with the narrower rationale among the cases at issue. The test concerns the scope of an ancient textual analogy. -/
namespace Talmud.TwoGeneralizationsFromTheBlasphemer
open Catalog

def words : List String := ["הלכה:", "מָה", "טַעְמָא", "דְּרַבִּי", "לִיעֶזֶר.", "מָה", "מְגַדֵּף", "עַל", "יְדֵי", "שֶׁנִּסְקַל", "נִתְלָה.", "אַף", "אֲנִי", "אָבִיא", "שְׁאָר", "כָּל", "הַנִּסְקָלִין", "שֶׁיְּהוּ", "נִתְלִין.", "מָה", "טַעְמוּן", "דְּרַבָּנִן.", "מָה", "הַמְּגַדֵּף", "עַל", "יְדֵי", "שֶׁפָּשַׁט", "יָדוֹ", "בְּעִיקַּר", "נִתְלָה.", "אַף", "אֲנִי", "אַרְבֶּה", "שְׁאָר", "כָּל", "הַפּוֹשְׁטִין", "יְדֵיהֶן", "בְּעִיקַּר", "לִהְיוֹת", "נִתְלִין."]
def context6s6p1 : List String := ["משנה:", "כָּל", "הַנִּסְקָלִין", "נִתְלִין", "דִּבְרֵי", "רִבִּי", "אֱלִיעֶזֶר", "וַחֲכָמִים", "אוֹמְרִים", "אֵינוֹ", "נִתְלֶה", "אֶלָּא", "הַמְגַדֵּף", "וְהָעוֹבֵד", "עֲבוֹדָה", "זָרָה.", "הָאִישׁ", "תּוֹלִין", "אוֹתוֹ", "פָּנָיו", "כְּלַפֵּי", "הָעָם", "וְהָאִשָּׁה", "פָּנֶיהָ", "כְּלַפֵּי", "הָעֵץ", "דִּבְרֵי", "רִבִּי", "לִיעֶזֶר", "וַחֲכָמִים", "אוֹמְרִים", "הָאִישׁ", "נִתְלֶה", "וְאֵין", "הָאִשָּׁה", "נִתְלֵית.", "אָמַר", "לָהֶן", "רִבִּי", "אֱלִיעֶזֶר", "מַעֲשֶׂה", "בְשִׁמְעוֹן", "בֶּן", "שֶׁטָח", "שֶׁתָּלָה", "נָשִׁים", "בְּאַשְׁקְלוֹן.", "אָמְרוּ", "לוֹ", "שְׁמוֹנִים", "נָשִׁים", "תָּלָה", "וְאֵין", "דָּנִין", "שְׁנַיִם", "בְּיוֹם", "אֶחָד."]


def extensionRule (samePenalty challengesPrinciple broad : Bool) :=
  samePenalty && (broad || challengesPrinciple)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 2 = ["דְּרַבִּי", "לִיעֶזֶר."]) else
  false

theorem commonInstance (b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context6s6p1.drop 7).take 9 = ["וַחֲכָמִים", "אוֹמְרִים", "אֵינוֹ", "נִתְלֶה", "אֶלָּא", "הַמְגַדֵּף", "וְהָעוֹבֵד", "עֲבוֹדָה", "זָרָה."] ∧
     (words.drop 5).take 6 = ["מָה", "מְגַדֵּף", "עַל", "יְדֵי", "שֶׁנִּסְקַל", "נִתְלָה."] ∧
     (words.drop 22).take 8 = ["מָה", "הַמְּגַדֵּף", "עַל", "יְדֵי", "שֶׁפָּשַׁט", "יָדוֹ", "בְּעִיקַּר", "נִתְלָה."]) ∧
    (extensionRule true true b = true ∧ extensionRule true false true ≠ extensionRule true false false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem scopeDifference (p c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context6s6p1.drop 7).take 9 = ["וַחֲכָמִים", "אוֹמְרִים", "אֵינוֹ", "נִתְלֶה", "אֶלָּא", "הַמְגַדֵּף", "וְהָעוֹבֵד", "עֲבוֹדָה", "זָרָה."] ∧
     (words.drop 11).take 8 = ["אַף", "אֲנִי", "אָבִיא", "שְׁאָר", "כָּל", "הַנִּסְקָלִין", "שֶׁיְּהוּ", "נִתְלִין."] ∧
     (words.drop 30).take 10 = ["אַף", "אֲנִי", "אַרְבֶּה", "שְׁאָר", "כָּל", "הַפּוֹשְׁטִין", "יְדֵיהֶן", "בְּעִיקַּר", "לִהְיוֹת", "נִתְלִין."]) ∧
    (extensionRule p c true ≠ extensionRule p c false ↔ p = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.TwoGeneralizationsFromTheBlasphemer
