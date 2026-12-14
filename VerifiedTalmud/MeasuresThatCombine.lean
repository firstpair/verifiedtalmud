import VerifiedTalmud.Catalog
/-! 4:2:2–3. The flag records whether the added measure is of the same kind as the dough. The flag records whether the measure can be redeemed and so become liable. Rabbi Bun bar Ḥiyya had raised the question. -/
namespace Talmud.MeasuresThatCombine
open Catalog

def paragraph2 : List String := ["הלכה:", "נִיתְנֵי", "אוֹרֶז", "וְלֹא", "נִיתְנֵי", "תְרוּמָה.", "אִילּוּ", "תַנִּינָן", "אוֹרֶז", "וְלֹא", "תַנִּינָן", "תְּרוּמָה", "הֲוִינָן", "אָמְרִין", "אוֹרֶז", "עַל", "יְדֵי", "שֶׁאֵינוֹ", "מִמִּינוֹ", "אֵינוֹ", "מִצְטָרֵף.", "תְּרוּמָה", "עַל", "יְדֵי", "שֶׁהִיא", "מִמִּינָהּ", "מִצְטָרֵף.", "הֲוֵי", "צוֹרְכָה", "מִיתְנֵי", "תְרוּמָה.", "אוֹ", "אִילּוּ", "תַנִּינָן", "תְּרוּמָה", "וְלֹא", "תַנִּינָן", "אוֹרֶז", "הֲוִינָן", "אָמְרִין", "תְּרוּמָה", "עַל", "יְדֵי", "שֶׁהִיא", "אֵינָהּ", "נִגְרֶרֶת", "אֵינָה", "מִצְטָרֶפֶת.", "אוֹרֶז", "עַל", "יְדֵי", "שֶׁהוּא", "נִגְרָר", "מִצְטָרֵף.", "הֲוֵי", "צוֹרְכָה", "מִיתְנֵי", "אוֹרֶז", "וְצוֹרְכָה", "מִיתְנֵי", "תְרוּמָה."]
def paragraph3 : List String := ["קַב", "אוֹרֶז", "אֵינוֹ", "מִצְטָרֵף", "קַב", "מְדוּמָּע", "אֵינוֹ", "מִצְטָרֵף.", "קַב", "תְּרוּמָה", "אֵינוֹ", "מִצְטָרֵף.", "קַב", "הַגּוֹי", "אֵינוֹ", "מְצָרֵף.", "קַב", "מִין", "אַחֵר", "מְצָרֵף.", "קַב", "אִשָּׁה", "אֲחֶרֶת", "מְצָרֵף.", "קַב", "חָדָשׁ", "מְצָרֵף.", "קַב", "דָּבָר", "שֶׁנִּיטְּלָה", "חַלָּתוֹ", "מִן", "הָאֶמְצַע", "מִצְטָרֵף.", "וְרִבִּי", "בּוּן", "בַּר", "חִיָיה", "בָּעֵי", "קַב", "חַלָּה", "מַהוּ", "שֶׁיְּצָרֵף.", "תַּנִּי", "רִבִּי", "חֲלַפְתָּא", "בֶּן", "שָׁאוּל", "קַב", "הֶקְדֵּשׁ", "מְצָרֵף.", "קַב", "חַלָּה", "אֵינוֹ", "מְצָרֵף.", "מַה", "בֵין", "הֶקְדֵּשׁ", "וּמַה", "בֵין", "חַלָּה.", "הֶקְדֵּשׁ", "רָאוּי", "הוּא", "לִפְדּוֹתוֹ", "וּלְחַיְיבוֹ.", "חַלָּה", "אֵינוֹ", "רָאוּי", "לִפְדּוֹתָהּ", "וּלְחַיְיבָהּ."]

def words : List String := paragraph2 ++ paragraph3
abbrev riceJoins (sameKind : Bool) := sameKind
abbrev joins (redeemable : Bool) := redeemable

def inPassage (p : Person) : Bool :=
  if p = «rebbi-halaphta-b-shal» then decide ((words.drop 106).take 3 = ["חֲלַפְתָּא", "בֶּן", "שָׁאוּל"]) else
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 96).take 3 = ["בּוּן", "בַּר", "חִיָיה"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rebbi-halaphta-b-shal» = true ∧
     inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     (words.drop 14).take 7 = ["אוֹרֶז", "עַל", "יְדֵי", "שֶׁאֵינוֹ", "מִמִּינוֹ", "אֵינוֹ", "מִצְטָרֵף."]) ∧
    (riceJoins k = false ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (r : Bool) :
    (inPassage «rebbi-halaphta-b-shal» = true ∧
     inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     (words.drop 109).take 3 = ["קַב", "הֶקְדֵּשׁ", "מְצָרֵף."] ∧
     (words.drop 112).take 4 = ["קַב", "חַלָּה", "אֵינוֹ", "מְצָרֵף."] ∧
     (words.drop 122).take 4 = ["הֶקְדֵּשׁ", "רָאוּי", "הוּא", "לִפְדּוֹתוֹ"]) ∧
    (joins r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MeasuresThatCombine
