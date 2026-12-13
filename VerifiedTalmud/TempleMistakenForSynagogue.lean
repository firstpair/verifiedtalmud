import VerifiedTalmud.Catalog
/-! 2:1:11. The exchange between Rav Ḥisda and Rabbi Yose distinguishes losing track of the place from losing track of impurity. Where precisely one fact is retained, knowledge of impurity identifies the lapse about place. Knowing both facts and overlooking both facts are equally outside the two single-lapse examples. This classification makes no ruling about liability in those other cases. -/
namespace Talmud.TempleMistakenForSynagogue
open Catalog

def words : List String := ["רַב", "חִסְדָּא", "בָעֵי.", "נִכְנַס", "לַמִּקָדָּשׁ", "כְּסָבוּר", "כְּנֶסֶת", "מָהוּ.", "אָמַר", "רִבִּי", "יוֹסֵי.", "כֵּן", "אָנוּ", "אוֹמְרִים.", "הָיָה", "יוֹדֵעַ", "שֶׁיֵּשׁ", "טוּמְאָה", "בָעוֹלָם", "אֶלָּא", "אֵינוֹ", "יוֹדֵעַ", "אִם", "חַיָיבִין", "עָלֶיהָ", "קָרְבָּן", "לֹא", "כָּל", "שֶׁכֵּן", "שֶׁתְּהֵא", "יְדִיעָה.", "אֶלָּא", "כִּי", "אֲנָן", "קַיָימִין", "בְּבָרִיא", "לֹו", "שֶׁטָּמֵא", "וְנֶעֱלָם", "מִמֶּנּוּ", "מִקְדָּשׁ", "וְנִכְנַס", "לַמִּקְדָּשׁ.", "וָכָא", "בְּבָרִיא", "לֹו", "שֶׁהוּא", "מִקְדָּשׁ", "וְנֶעֶלְמָה", "מִמֶּנּוּ", "טוּמְאָה", "וְנִכְנַס", "לַמִּקְדָּשׁ."]

def lostOne (knowsPlace knowsImpurity : Bool) := knowsPlace != knowsImpurity

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 2 = ["רַב", "חִסְדָּא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 9).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (p i : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 3).take 5 = ["נִכְנַס", "לַמִּקָדָּשׁ", "כְּסָבוּר", "כְּנֶסֶת", "מָהוּ."] ∧
     (words.drop 35).take 6 = ["בְּבָרִיא", "לֹו", "שֶׁטָּמֵא", "וְנֶעֱלָם", "מִמֶּנּוּ", "מִקְדָּשׁ"] ∧
     (words.drop 44).take 7 = ["בְּבָרִיא", "לֹו", "שֶׁהוּא", "מִקְדָּשׁ", "וְנֶעֶלְמָה", "מִמֶּנּוּ", "טוּמְאָה"]) ∧
    (lostOne p i = true → (i = true ↔ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

theorem consequence (p i : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 38).take 3 = ["וְנֶעֱלָם", "מִמֶּנּוּ", "מִקְדָּשׁ"] ∧
     (words.drop 48).take 5 = ["וְנֶעֶלְמָה", "מִמֶּנּוּ", "טוּמְאָה", "וְנִכְנַס", "לַמִּקְדָּשׁ."]) ∧
    (lostOne p i = false ↔ (p = true ∧ i = true) ∨ (p = false ∧ i = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

end Talmud.TempleMistakenForSynagogue
