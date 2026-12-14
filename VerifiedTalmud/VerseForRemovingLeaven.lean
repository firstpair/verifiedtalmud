import VerifiedTalmud.Catalog
/-! 1:1:2. Days are dates of the month. Eating from the fifteenth to the twenty-first is seven days; starting on the fourteenth would make eight. The flags mark that eating matza for seven days and the end on the twenty-first are already written. Since both are, the verse refers to removing leaven. -/
namespace Talmud.VerseForRemovingLeaven
open Catalog

def words : List String := ["הלכה:", "אוֹר", "לְאַרְבָּעָה", "עָשָׂר", "כול׳.", "כָּתוּב", "וּשְׁמַרְתֶּם", "אֶת", "הַמַּצּוֹת", "כִּי", "בְּעֶצֶם", "הַיּוֹם", "הַזֶּה", "הוֹצֵאתִי", "אֶת", "צִבְאוֹתֵיכֶם", "מֵאֶרֶץ", "מִצְרָיִם.", "בָּרִאשׁוֹן", "בְּאַרְבָּעָה", "עָשָׂר", "יוֹם", "לַחוֹדֶשׁ", "בָּעֶרֶב", "תֹּאכְלוּ", "מַצּוֹת", "וגו׳.", "מָה", "אֲנָן", "קַיָימִין.", "אִם", "לַאֲכִילַת", "מַצָּה.", "כְּבָר", "כָּתוּב", "שִׁבְעַת", "יָמִים", "מַצּוֹת", "תֹּאכֵלוּ.", "וְאִם", "לוֹמַר", "שֶׁמַּתְחִיל", "בְּאַרְבָּעָה", "עָשָׂר.", "וְהָכְתִיב", "עַד", "יוֹם", "הָאֶחָד", "וְעֶשְׂרִים", "לַחוֹדֶשׁ.", "אֶלָּא", "אִם", "אֵינוֹ", "עִנְיָין", "לַאֲכִילַת", "מַצָּה", "תְּנֵיהוּ", "עִנְיָין", "לְבִיעוּר", "חָמֵץ."]

abbrev matzahDays (start stop : Nat) : Nat := stop - start + 1
abbrev refersToRemoval (eatingWritten endWritten : Bool) : Bool := eatingWritten && endWritten

theorem textualCase  :
    ((words.drop 35).take 3 = ["שִׁבְעַת", "יָמִים", "מַצּוֹת"]) ∧
    (matzahDays 15 21 = 7 ∧ matzahDays 14 21 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t e : Bool) :
    ((words.drop 56).take 3 = ["תְּנֵיהוּ", "עִנְיָין", "לְבִיעוּר"]) ∧
    (refersToRemoval true true = true ∧ refersToRemoval false e = false ∧ refersToRemoval t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases e <;> decide

end Talmud.VerseForRemovingLeaven
