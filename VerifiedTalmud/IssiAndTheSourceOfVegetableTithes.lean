import VerifiedTalmud.Catalog
/-! 1:1:3–4. Separate the preceding exclusion of inedible seeds from Issi’s distinct case of vegetables. His stated source is the sages. Within the two-source model the rabbinic rule is then necessary and sufficient. The result concerns the source of obligation, not the rate. -/
namespace Talmud.IssiAndTheSourceOfVegetableTithes
open Catalog

def paragraph3 : List String := ["אִית", "דְּבָעֵי", "מִישְׁמְעִינָהּ", "מִן", "הָדָא.", "עַשֵּׂר", "תְּעַשֵּׂר", "כְּלָל.", "אֵת", "כָּל", "תְּבוּאַת", "זַרְעֶךָ", "פְּרָט.", "כְּלָל", "וּפְרָט", "אֵין", "בִּכְלָל", "אֶלָּא", "מַה", "שֶׁבִּפְרָט.", "אֵין", "לִי", "אֶלָּא", "תְבוּאָה.", "קִיטְנִית", "מְנַיִין.", "תַּלמוּד", "לוֹמַר", "וְכָל", "מַעֲשֵׂר", "הָאָרֶץ", "מִזֶּרַע", "הָאָרֶץ", "מִפְּרִי", "הָעֵץ", "לַיי", "הוּא.", "לְרַבּוֹת", "זֶרַע", "שׁוּם", "שַׁחֲלַיִים", "וְגַרְגִּר.", "אוֹ", "יָכוֹל", "שֶׁאֲנִי", "מַרְבֶּה", "לוּף", "הָעֶלְיוֹן", "וְזֶרַע", "כְּרֵישִׁין", "זֶרַע", "בְּצָלִים", "זֶרַע", "לֶפֶת", "וּצְנוֹנוֹת", "וּשְׁאָר", "זֵירְעוֹנִי", "גִינָּה", "שֶׁאֵין", "נֶאֱכָלִין.", "תַּלמוּד", "לוֹמַר", "מִזֶּרַע", "הָאָרֶץ.", "וְלֹא", "כָל", "זֶרַע", "הָאָרֶץ.", "פְּרִי", "הָעֵץ", "לְרַבּוֹת", "כָּל", "פֵּירוֹת", "הָאִילָן.", "יָכוֹל", "שֶׁאֲנִי", "מַרְבֶּה", "חָרוּבֵי", "שִׁיטָּה", "וְצַלְמוֹנָה", "וְחָרוּבֵי", "גְרוֹרָה.", "תַּלמוּד", "לוֹמַר", "מִפְּרִי", "הָעֵץ", "לֹא", "כָּל", "פֵּירוֹת", "הָאִילָן."]
def paragraph4 : List String := ["יְרָקוֹת", "מְנַיִין.", "אִיסִּי", "בֶּן", "יְהוּדָה", "אוֹמֵר", "הַמַּעְשְׂרוֹת", "לִירָקוֹת", "מִדִּבְרֵיהֶן."]

def words : List String := paragraph3 ++ paragraph4
abbrev obligated71 (verse enactment : Bool) := verse || enactment

def inPassage (p : Person) : Bool :=
  if p = «issi-b-yehudah» then decide ((words.drop 92).take 3 = ["אִיסִּי", "בֶּן", "יְהוּדָה"]) else
  false

theorem textualCase  :
    (inPassage «issi-b-yehudah» = true ∧
     (words.drop 55).take 5 = ["וּשְׁאָר", "זֵירְעוֹנִי", "גִינָּה", "שֶׁאֵין", "נֶאֱכָלִין."] ∧
     (words.drop 62).take 6 = ["מִזֶּרַע", "הָאָרֶץ.", "וְלֹא", "כָל", "זֶרַע", "הָאָרֶץ."] ∧
     (words.drop 92).take 7 = ["אִיסִּי", "בֶּן", "יְהוּדָה", "אוֹמֵר", "הַמַּעְשְׂרוֹת", "לִירָקוֹת", "מִדִּבְרֵיהֶן."]) ∧
    (obligated71 false false = false ∧ obligated71 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «issi-b-yehudah» = true ∧
     (words.drop 90).take 9 = ["יְרָקוֹת", "מְנַיִין.", "אִיסִּי", "בֶּן", "יְהוּדָה", "אוֹמֵר", "הַמַּעְשְׂרוֹת", "לִירָקוֹת", "מִדִּבְרֵיהֶן."]) ∧
    (obligated71 false r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.IssiAndTheSourceOfVegetableTithes
