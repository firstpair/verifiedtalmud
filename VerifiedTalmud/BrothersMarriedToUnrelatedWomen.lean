import VerifiedTalmud.Catalog
/-! 14:7:1. Compare the two sets of marriages to unrelated women. The shared instruction is to marry the widow with the option of later divorce. Restrict the inputs to the pairings explicitly described. Keep the hearing wife as the widow in both cases. In the second household the surviving brother is deaf and the text bars subsequent divorce. -/
namespace Talmud.BrothersMarriedToUnrelatedWomen
open Catalog

def words : List String := ["משנה:", "שְׁנֵי", "אַחִין", "פִּקְחִין", "נְשׂוּאִין", "לִשְׁתֵּי", "נוֹכְרִיּוֹת", "אַחַת", "חֵרֶשֶׁת", "וְאַחַת", "פִּיקַּחַת", "מֵת", "פִּיקֵּחַ", "בַּעַל", "הַחֵרֶשֶׁת", "מַה", "יַעֲשֶׂה", "פִּקֵּחַ", "בַּעַל", "הַפִּיקַּחַת", "כּוֹנֶס", "וְאִם", "רָצָה", "לְהוֹצִיא", "יוֹצִיא.", "מֵת", "פִּקֵּחַ", "בַּעַל", "הַפִּיקַּחַת", "מַה", "יַעֲשֶׂה", "פִיקֵּחַ", "בַּעַל", "הַחֵרֶשֶׁת", "אוֹ", "חוֹלֵץ", "אוֹ", "מְיַיבֵּם.", "שְׁנֵי", "אַחִין", "אֶחָד", "חֵרֵשׁ", "וְאֶחָד", "פִּיקֵּחַ", "נְשׂוּאִין", "לִשְׁתֵּי", "נוֹכְרִיּוֹת", "אַחַת", "חֵרֶשֶׁת", "וְאַחַת", "פִּיקַּחַת", "מֵת", "חֵרֵשׁ", "בַּעַל", "הַחֵרֶשֶׁת", "מַה", "יַעֲשֶׂה", "פִּקֵּחַ", "בַּעַל", "הַפִּיקַּחַת", "כּוֹנֶס", "וְאִם", "רָצָה", "לְהוֹצִיא", "יוֹצִיא.", "מֵת", "פִּקֵּחַ", "בַּעַל", "הַפִּיקַּחַת", "מַה", "יַעֲשֶׂה", "חֵרֵשׁ", "בַּעַל", "הַחֵרֶשֶׁת", "כּוֹנֵס", "וְאֵינוֹ", "מוֹצִיא", "לְעוֹלָם."]


inductive Course where
  | mayDivorce | choice | cannotDivorce
  deriving DecidableEq
def course (bothBrothersHearing widowHearing : Bool) : Course :=
  if !widowHearing then .mayDivorce
  else if bothBrothersHearing then .choice else .cannotDivorce

theorem unchangedChoiceAfterMarriage (b w : Bool) :
    ((words.drop 11).take 14 = ["מֵת", "פִּיקֵּחַ", "בַּעַל", "הַחֵרֶשֶׁת", "מַה", "יַעֲשֶׂה", "פִּקֵּחַ", "בַּעַל", "הַפִּיקַּחַת", "כּוֹנֶס", "וְאִם", "רָצָה", "לְהוֹצִיא", "יוֹצִיא."] ∧
     (words.drop 51).take 14 = ["מֵת", "חֵרֵשׁ", "בַּעַל", "הַחֵרֶשֶׁת", "מַה", "יַעֲשֶׂה", "פִּקֵּחַ", "בַּעַל", "הַפִּיקַּחַת", "כּוֹנֶס", "וְאִם", "רָצָה", "לְהוֹצִיא", "יוֹצִיא."]) ∧
    ((course true w = course false w ↔ w = false) ∧ (course b w = .mayDivorce ↔ w = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases w <;> decide

theorem hearingWidow (b : Bool) :
    ((words.drop 25).take 13 = ["מֵת", "פִּקֵּחַ", "בַּעַל", "הַפִּיקַּחַת", "מַה", "יַעֲשֶׂה", "פִיקֵּחַ", "בַּעַל", "הַחֵרֶשֶׁת", "אוֹ", "חוֹלֵץ", "אוֹ", "מְיַיבֵּם."] ∧
     (words.drop 65).take 13 = ["מֵת", "פִּקֵּחַ", "בַּעַל", "הַפִּיקַּחַת", "מַה", "יַעֲשֶׂה", "חֵרֵשׁ", "בַּעַל", "הַחֵרֶשֶׁת", "כּוֹנֵס", "וְאֵינוֹ", "מוֹצִיא", "לְעוֹלָם."]) ∧
    ((course b true = .choice ↔ b = true) ∧ (course b true = .cannotDivorce ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BrothersMarriedToUnrelatedWomen
