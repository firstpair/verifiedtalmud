import VerifiedTalmud.Catalog
/-! 1:4:9. For the five listed liquids the Sages and Rabbi Shimon agree about prohibition when the contact was seen. Mere exposure leaves them divided. The observed contact changes the Sages’ assessment. For Rabbi Shimon, who already restricts exposure alone, the observation leaves the outcome unchanged. -/
namespace Talmud.ShimonAndTheObservedPeck
open Catalog

def words : List String := ["הַשֶּׁמֶן", "וְהַחוֹמֶץ", "הַצִּיר", "וְהַמּוּרִיֵיס", "וְהַדְּבָשׁ", "אֵין", "בָּהֶן", "מִשּׁוּם", "גִּילּוּי.", "וְרִבִּי", "שִׁמְעוֹן", "אוֹסֵר.", "מוֹדִין", "חֲכָמָים", "לְרִבִּי", "שִׁמְעוֹן", "כְּשֶׁרָאוּ", "אוֹתוֹ", "נוֹקֵר.", "וְתַנֵּי", "כֵן.", "אֲבַטִּיחַ", "שֶׁנִּיקָר", "וְאָכְלוּ", "מִמֶּנּוּ", "עֲשָׂרָה", "בְנֵי", "אָדָם", "וְכֵן", "יַיִן", "שֶׁנִּתְגַּלֶּה", "וְשָׁתוּ", "מִמֶּנּו", "עֲשָׂרָה", "בְנֵי", "אָדָם", "אָסוּר", "לוֹכַל", "וְלִשְׁתּוֹת", "אַחֲרֵיהֶן.", "אֲנִי", "אוֹמֵר.", "אֶירֶס", "שׁוֹקֵעַ", "הָיָה."]

def shimon (_observed : Bool) := true
def sages (observed : Bool) := observed

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 14).take 2 = ["לְרִבִּי", "שִׁמְעוֹן"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 9 = ["הַשֶּׁמֶן", "וְהַחוֹמֶץ", "הַצִּיר", "וְהַמּוּרִיֵיס", "וְהַדְּבָשׁ", "אֵין", "בָּהֶן", "מִשּׁוּם", "גִּילּוּי."] ∧
     (words.drop 9).take 3 = ["וְרִבִּי", "שִׁמְעוֹן", "אוֹסֵר."] ∧
     (words.drop 12).take 7 = ["מוֹדִין", "חֲכָמָים", "לְרִבִּי", "שִׁמְעוֹן", "כְּשֶׁרָאוּ", "אוֹתוֹ", "נוֹקֵר."]) ∧
    (shimon o = sages o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 7 = ["מוֹדִין", "חֲכָמָים", "לְרִבִּי", "שִׁמְעוֹן", "כְּשֶׁרָאוּ", "אוֹתוֹ", "נוֹקֵר."]) ∧
    ((sages o ≠ sages true ↔ o = false) ∧ shimon o = shimon true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ShimonAndTheObservedPeck
