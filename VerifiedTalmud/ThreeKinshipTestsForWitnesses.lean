import VerifiedTalmud.Catalog
/-! 4:1:10–11. The reciprocal parent and child example supplies the first exclusion. Even when that test is clear, kinship with another witness or a judge remains a separate obstacle. Consider only the joint prerequisite for the sanction. Changing the second finding affects that prerequisite exactly when the first witness was already discredited. -/
namespace Talmud.ThreeKinshipTestsForWitnesses
open Catalog

def paragraph10 : List String := ["כְּתִיב", "לֹא", "יוּמְתוּ", "אָבוֹת", "עַל", "בָּנִים", "וגו׳.", "וַהֲלֹא", "כְּבָר", "נֶאֱמַר", "אִישׁ", "בְּחֶטְאוֹ", "יוּמָת.", "מַה", "תַלְמוּד", "לוֹמַר", "לֹא", "יוּמְתוּ", "אָבוֹת", "עַל", "בָּנִים.", "אֶלָּא", "שֶׁלֹּא", "יוּמְתוּ", "בָנִים", "בְּעֵדוּת", "אָבוֹת", "וְאָבוֹת", "בְּעֵידוּת", "בָּנִים.", "מִיכָּן", "שֶׁלֹּא", "יְהוּ", "הָעֵדִים", "קְרוֹבִין", "שֶׁלַּנִּידוֹנִין."]
def paragraph11 : List String := ["וּמְנַיִין", "שֶׁלֹּא", "יְהוּ", "הָעֵדִים", "קְרוֹבִין", "זֶה", "לָזֶה.", "הַגַּע", "עַצְמָךְ", "שֶׂהוּזְמוּ", "לֹא", "מִפִּיהֶן", "נֶהֱרָגִין.", "וּמְנַיִין", "שֶׁלֹּא", "יְהוּ", "הָעֵדִים", "קְרוֹבִים", "שֶׁלַּדַּיָינִין.", "הַגַּע", "עַצְמָךְ", "שֶׂאִם", "הוּזָם", "אֶחָד", "מֵהֶם", "אֵינוֹ", "נֶהֱרַג", "עַד", "שֶׁיּוּזָם", "חֲבֵירוֹ.", "אִם", "אוֹמֵר", "אַתְּ", "כֵּן", "נִמְצָא", "נֶהֱרַג", "עַל", "פִּיו."]

def words : List String := paragraph10 ++ paragraph11
abbrev unrelated160 (party colleague judge : Bool) := !party && !colleague && !judge
abbrev joint160 (a b : Bool) := a && b

theorem textualCase (c j : Bool) :
    ((words.drop 22).take 8 = ["שֶׁלֹּא", "יוּמְתוּ", "בָנִים", "בְּעֵדוּת", "אָבוֹת", "וְאָבוֹת", "בְּעֵידוּת", "בָּנִים."] ∧
     (words.drop 30).take 6 = ["מִיכָּן", "שֶׁלֹּא", "יְהוּ", "הָעֵדִים", "קְרוֹבִין", "שֶׁלַּנִּידוֹנִין."] ∧
     (words.drop 36).take 7 = ["וּמְנַיִין", "שֶׁלֹּא", "יְהוּ", "הָעֵדִים", "קְרוֹבִין", "זֶה", "לָזֶה."] ∧
     (words.drop 49).take 6 = ["וּמְנַיִין", "שֶׁלֹּא", "יְהוּ", "הָעֵדִים", "קְרוֹבִים", "שֶׁלַּדַּיָינִין."]) ∧
    (unrelated160 false c j = false ↔ c = true ∨ j = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases j <;> decide

theorem consequence (a : Bool) :
    ((words.drop 61).take 5 = ["אֵינוֹ", "נֶהֱרַג", "עַד", "שֶׁיּוּזָם", "חֲבֵירוֹ."]) ∧
    (joint160 a true ≠ joint160 a false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ThreeKinshipTestsForWitnesses
