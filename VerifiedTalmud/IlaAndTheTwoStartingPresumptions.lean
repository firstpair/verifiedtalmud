import VerifiedTalmud.Catalog
/-! 6:4:4. Rabbi Ila starts the sister inside the relevant family circle and the betrothed woman outside. Before either change the outcomes are opposite, as they are after both changes. Agreement on inclusion requires that the sister has not left while the betrothed woman has entered. A common word about kinship cannot settle both questions without the relationship. -/
namespace Talmud.IlaAndTheTwoStartingPresumptions
open Catalog

def words : List String := ["אָחוֹת", "מוּכַּת", "עֵץ.", "רִבִּי", "מֵאִיר", "וְרִבִּי", "שִׁמְעוֹן", "אוֹמְרִים.", "לֹא", "יִטַּמָּא", "לָהּ.", "וַחֲכָמִים", "אוֹמְרִים.", "יִטַּמָּא", "לָהּ.", "יְאוּת", "רִבִּי", "מֵאִיר", "וְרִבִּי", "שִׁמְעוֹן", "עַל", "דַּעְתִּין", "דְּאִילֵּין", "תַּנַּיָיא.", "מִחְלַפְתָּה", "שִׁיטָּתִין", "דְּרַבָּנִן.", "תַּמָּן", "אִינּוּן", "אָמְרִין.", "נַעֲרָה.", "לֹא", "בוֹגֶרֶת.", "בְּתוּלָה.", "לֹא", "מוּכַּת", "עֵץ.", "וְהָכָא", "אִינּוּן", "אָמְרִין", "הָכֵין.", "אָמַר", "רִבִּי", "הִילָא.", "כָּל", "מִדְרָשׁ", "בְּעִנְיָינוֹ.", "תַּמָּן", "וְלַאֲחוֹתוֹ", "הַבְּתוּלָה", "פְּרָט", "לָאֲנוּסָה", "וְלִמְפוּתָּה.", "אוֹ", "יָכוֹל", "שֶׁאֲנִי", "מוֹצִיא", "אֶת", "מוּכַּת", "עֵץ.", "תַּלמוּד", "לוֹמַר", "אֲשֶּׁר", "לֹא", "הָיְתָה", "לְאִישׁ.", "אֶת", "שֶׁהָיְתָה", "בִידֵי", "אִישׁ.", "לֹא", "שֶׁהָיְתָה", "בְדָבָר", "אַחֵר.", "הַקְּרוֹבָה", "לְרַבּוֹת", "אֶת", "הָאֲרוּסָה.", "אֵלָיו", "לְרַבּוֹת", "אֶת", "הַבּוֹגֶרֶת.", "מִחְלְפָה", "שִׁיטָּתִין", "דְּרַבָּנִין.", "תַּמָּן", "אִינּוּן", "אָמְרִין.", "קָרוֹב.", "לֹא", "אֲרוּסָה.", "אֵלָיו.", "לֹא", "גְּרוּשָׁה.", "וְהָכָא", "אִינּוּן", "אָמְרִין", "הָכֵין.", "אָמַר", "רִבִּי", "הִילָא.", "כָּל", "מִדְרָשׁ", "בְּעִנְיָינוֹ.", "אֲחוֹתוֹ", "לְעוֹלָם", "הִיא", "בִּפְנִים", "עַד", "שֶׁתֵּצֵא", "לַחוּץ.", "אֲרוּסָתוֹ", "לְעוֹלָם", "הִיא", "בַּחוּץ", "עַד", "שֶׁתִּיכָּנֵס", "לִפְנִים."]

def sister (leftFamily : Bool) := !leftFamily
def betrothed (enteredFamily : Bool) := enteredFamily

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 42).take 2 = ["רִבִּי", "הִילָא."]) else
  if p = «rabbi-meir» then decide ((words.drop 3).take 2 = ["רִבִּי", "מֵאִיר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 2 = ["וְרִבִּי", "שִׁמְעוֹן"]) else
  false

theorem textualCase (l e : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 44).take 3 = ["כָּל", "מִדְרָשׁ", "בְּעִנְיָינוֹ."] ∧
     (words.drop 104).take 7 = ["אֲחוֹתוֹ", "לְעוֹלָם", "הִיא", "בִּפְנִים", "עַד", "שֶׁתֵּצֵא", "לַחוּץ."] ∧
     (words.drop 111).take 7 = ["אֲרוּסָתוֹ", "לְעוֹלָם", "הִיא", "בַּחוּץ", "עַד", "שֶׁתִּיכָּנֵס", "לִפְנִים."]) ∧
    (sister l ≠ betrothed e ↔ l = e) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases e <;> decide

theorem consequence (l e : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 104).take 7 = ["אֲחוֹתוֹ", "לְעוֹלָם", "הִיא", "בִּפְנִים", "עַד", "שֶׁתֵּצֵא", "לַחוּץ."] ∧
     (words.drop 111).take 7 = ["אֲרוּסָתוֹ", "לְעוֹלָם", "הִיא", "בַּחוּץ", "עַד", "שֶׁתִּיכָּנֵס", "לִפְנִים."]) ∧
    ((sister l = true ∧ betrothed e = true) ↔ l = false ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases e <;> decide

end Talmud.IlaAndTheTwoStartingPresumptions
