import VerifiedTalmud.Catalog
/-! 15:3:3. The owner rules out his own work. Treat the reported growth as the other possible cause in this narrative, without making his choice a general law. Record closure of the breach and sustenance from the caper bush as the two outcomes of this story. -/
namespace Talmud.TheVineyardBreachAndTheCaperBush
open Catalog

def words : List String := ["מַעֲשֶׂה", "בְחָסִיד", "אֶחָד", "שֶׁיָּצָא", "לְטַיֵיל", "בְּכַרְמוֹ", "בַשַּׁבָּת", "וְרָאָה", "שָׁם", "פִּירְצָה", "אַחַת", "וְחָשַׁב", "לְגַדְּרוֹ", "בְמוֹצָאֵי", "שַׁבָּת.", "אָמַר.", "הוֹאִיל", "וְחָשַׁבְתִּי", "לְגַדְּרָהּ", "אֵינִי", "גוֹדְרָהּ", "עוֹלָמִית.", "מַה", "פָעַל", "לוֹ", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא.", "זִימֵּן", "לוֹ", "סוּכָּה", "אַחַת", "שֶׁל", "נַצְפָּה", "וְעָלַת", "לְתוֹכָהּ", "וּגְדַרְתָּהּ.", "מִמֶּנָּה", "הָיָה", "נִיזּוֹן", "וּמִמֶּנָּה", "הָיָה", "מִתְפַּרְנֵס", "כָּל", "יָמָיו."]

abbrev sealed1187 (owner bush : Bool) := owner || bush
abbrev narrative1187 (bush : Bool) := (sealed1187 false bush,bush)

theorem textualCase (b : Bool) :
    ((words.drop 16).take 6 = ["הוֹאִיל", "וְחָשַׁבְתִּי", "לְגַדְּרָהּ", "אֵינִי", "גוֹדְרָהּ", "עוֹלָמִית."] ∧
     (words.drop 28).take 9 = ["זִימֵּן", "לוֹ", "סוּכָּה", "אַחַת", "שֶׁל", "נַצְפָּה", "וְעָלַת", "לְתוֹכָהּ", "וּגְדַרְתָּהּ."]) ∧
    (sealed1187 false b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    ((words.drop 28).take 9 = ["זִימֵּן", "לוֹ", "סוּכָּה", "אַחַת", "שֶׁל", "נַצְפָּה", "וְעָלַת", "לְתוֹכָהּ", "וּגְדַרְתָּהּ."] ∧
     (words.drop 37).take 8 = ["מִמֶּנָּה", "הָיָה", "נִיזּוֹן", "וּמִמֶּנָּה", "הָיָה", "מִתְפַּרְנֵס", "כָּל", "יָמָיו."]) ∧
    (narrative1187 true = (true,true) ∧ sealed1187 false true ≠ sealed1187 false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheVineyardBreachAndTheCaperBush
