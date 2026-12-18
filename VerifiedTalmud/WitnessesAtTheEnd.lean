import VerifiedTalmud.Catalog
/-! 9:8:1. The flag says whether the bills start at the same place with the witnesses between them. The flags say whether he wrote his own name, his father’s name and the word witness. -/
namespace Talmud.WitnessesAtTheEnd
open Catalog

def words : List String := ["משנה:", "שִׁיֵיר", "מִקְצָת", "הַגֵּט", "וּכְתָבוֹ", "בַּדַּף", "הַשֵׁנִי", "וְהָעֵדִים", "מִלְּמַטָּן", "כָּשֵׁר.", "חָתְמוּ", "עֵדִים", "בְּרֹאשׁ", "הַדַּף", "מִן", "הַצַּד", "אוֹ", "מֵאֲחוֹרָיו", "בְּגֵט", "פָּשׁוּט", "פָּסוּל.", "הִקִּיף", "רֹאשׁוֹ", "שֶׁלָּזֶה", "בְּצַד", "רֹאשׁוֹ", "שֶׁלָּזֶה", "וְהָעֵדִים", "בָּאֶמְצַע", "שְׁנֵיהֶם", "פְּסוּלִין.", "רֹאשׁוֹ", "שֶׁלָּזֶה", "בְּצַד", "סוֹפוֹ", "שֶׁלָּזֶה", "וְהָעֵדִים", "מִלְּמַטָּן", "אֶת", "שֶׁהָעֵדִים", "נִקְרִין", "בְּסוֹפוֹ", "כָּשֵׁר.", "גֵּט", "שֶׁכְּתָבוֹ", "עִבְרִית", "וְעֵדָיו", "יְוָונִית", "יְוָונִית", "וְעֵדָיו", "עִבְרִית", "עֵד", "אֶחָד", "עִבְרִי", "וְעֵד", "אֶחָד", "יְוָונִי", "כָּתַב", "הַסּוֹפֵר", "וָעֵד", "כָּשֵׁר.", "אִישׁ", "פְּלוֹנִי", "עֵד", "כָּשֵׁר.", "בֶּן", "אִישׁ", "פְּלוֹנִי", "עֵד", "כָּשֵׁר.", "אִישׁ", "פְּלוֹנִי", "בֶּן", "אִישׁ", "פְּלוֹנִי", "וְלֹא", "כָתַב", "עֵד", "כָּשֵׁר.", "כָּתַב", "חְנִיכָתוֹ", "וַחֲנִיכָתָהּ", "כָּשֵׁר.", "כָּךְ", "הָיוּ", "נְקִיָּי", "הַדַּעַת", "בִּירוּשָׁלֵם", "כּוֹתְבִין."]

abbrev validBills2188 (sameStart : Bool) : Nat := if sameStart then 0 else 1
abbrev signature2188 (named fathered witnessWord : Bool) := witnessWord || (named && fathered)

theorem textualCase  :
    ((words.drop 27).take 4 = ["וְהָעֵדִים", "בָּאֶמְצַע", "שְׁנֵיהֶם", "פְּסוּלִין."] ∧
     (words.drop 38).take 5 = ["אֶת", "שֶׁהָעֵדִים", "נִקְרִין", "בְּסוֹפוֹ", "כָּשֵׁר."]) ∧
    (validBills2188 true = 0 ∧ validBills2188 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n f w : Bool) :
    ((words.drop 70).take 9 = ["אִישׁ", "פְּלוֹנִי", "בֶּן", "אִישׁ", "פְּלוֹנִי", "וְלֹא", "כָתַב", "עֵד", "כָּשֵׁר."]) ∧
    (signature2188 n f w = true ↔ w = true ∨ (n = true ∧ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases f <;> cases w <;> decide

end Talmud.WitnessesAtTheEnd
