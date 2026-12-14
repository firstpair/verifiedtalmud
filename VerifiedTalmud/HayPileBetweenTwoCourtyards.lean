import VerifiedTalmud.Catalog
/-! 7:5:3. Height in handbreadths; below ten the hay no longer separates the courtyards, and only an eruv permits them. The flags mark closing the door and nullifying the domain; then he is forbidden and the other is permitted. -/
namespace Talmud.HayPileBetweenTwoCourtyards
open Catalog

def words : List String := ["תַּנֵּי.", "מַתְבֵּן", "שֶׁבֵּין", "שְׁתֵּי", "חֲצֵירוֹת.", "זֶה", "פוֹתֵחַ", "פִּתְחוֹ", "מִיכָּן", "וּמַאֲכִיל", "וְזֶה", "פוֹתֵחַ", "פִּתְחוֹ", "מִיכָּן", "וּמַאֲכִיל.", "נִתְמַעַט", "הַתֶּבֶן", "מֵעֲשָׂרָה", "טְפָחִים.", "שְׁנֵיהֶן", "אֲסוּרִין", "עַד", "שֶׁיָּעַרְבוּ.", "לְפִיכָךְ", "אִם", "רָצָה", "אֶחָד", "מֵהֶם", "לִסְתּוֹם", "אֶת", "פִּתְחוֹ", "וּלְבַטֵּל", "רְשׂוּתוֹ.", "הוּא", "אָסּור", "וַחֲבֵירוֹ", "מוּתָּר.", "(וְכֵן", "בְּבוֹר)", "[חָרִיץ]", "שֶׁבֵּין", "שְׁתֵּי", "חֲצֵירוֹת.", "הָדָא", "אָמְרָה.", "שֶׁאֵין", "מְבַטְּלִין", "מֵחָצֵר", "לְחָצֵר.", "הָדָה", "אָמְרָה.", "אֲפִילוּ", "לֹא", "עֵירְיבוּ.", "הָדָא", "אָמְרָה.", "אֲפִילוּ", "לֹא", "כִיוינוּ.", "הָדָא", "אָמְרָה.", "שֶׂאֵין", "שְׁתֵּי", "רְשׁוּיוֹת", "מִשְׁתַּמְּשׁוֹת", "בִּרְשׁוּת", "אַחַת.", "הָדָא", "אָמְרָה.", "לָזֶה", "בְפֶתַח", "וְלָזֶה", "בְפֶתַח", "שְׁנֵיהֶן", "אֲסוּרִין.", "וְכֵן", "הָבָּיִת", "שֶׁבֵּין", "שְׁתֵּי", "חֲצֵירוֹת.", "וּדְלֹא", "כְרִבִּי", "מֵאִיר", "דְּאָמַר.", "בָּיִת", "הַנָּעול", "אָסוּר."]

abbrev bothForbidden (height : Nat) (eruv : Bool) : Bool := decide (height < 10) && !eruv
abbrev fellowPermitted (closedDoor nullified : Bool) : Bool := closedDoor && nullified

theorem textualCase  :
    ((words.drop 15).take 3 = ["נִתְמַעַט", "הַתֶּבֶן", "מֵעֲשָׂרָה"]) ∧
    (bothForbidden 9 false = true ∧ bothForbidden 10 false = false ∧ bothForbidden 9 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    ((words.drop 33).take 3 = ["הוּא", "אָסּור", "וַחֲבֵירוֹ"]) ∧
    (fellowPermitted true n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.HayPileBetweenTwoCourtyards
