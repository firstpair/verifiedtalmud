import VerifiedTalmud.Catalog
/-! 3:2:20. Use welcome for the lot expected of the righteous. The exposition of Ecclesiastes 8 verse 14 evaluates the two reversed fortunes and leaves ordinary cases open. Exchange the moral status and the worldly outcome together. This models the rhetoric of the verse without predicting anyone’s fate. -/
namespace Talmud.ReversedFortunesInThisWorld
open Catalog

def words : List String := ["אֲשֶׁר", "יֵשׁ", "צַדִּיקִים", "וגו׳.", "אַשְׁרֵיהֶם", "הַצַּדִּיקִים", "שֶׁמַּגִּיעַ", "אֲלֵיהֶם", "כְּמַעֲשֶׂה", "הָרְשָׁעִים", "בָּעוֹלָם", "הַזֶּה.", "וַוי", "לָרְשָׁעִים", "שֶׁמַּגִּיעַ", "אֲלֵיהֶם", "כְּמַעֲשֶׂה", "הַצַּדִּיקִים", "בָּעוֹלָם", "הַזֶּה."]

inductive Verdict1785 where | fortunate | woe deriving DecidableEq
abbrev verdict1785 (just welcome : Bool) : Option Verdict1785 := if just == welcome then none else if just then some .fortunate else some .woe

theorem textualCase (j w : Bool) :
    ((words.drop 4).take 8 = ["אַשְׁרֵיהֶם", "הַצַּדִּיקִים", "שֶׁמַּגִּיעַ", "אֲלֵיהֶם", "כְּמַעֲשֶׂה", "הָרְשָׁעִים", "בָּעוֹלָם", "הַזֶּה."] ∧
     (words.drop 12).take 8 = ["וַוי", "לָרְשָׁעִים", "שֶׁמַּגִּיעַ", "אֲלֵיהֶם", "כְּמַעֲשֶׂה", "הַצַּדִּיקִים", "בָּעוֹלָם", "הַזֶּה."]) ∧
    (verdict1785 j w ≠ none ↔ j ≠ w) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases w <;> decide

theorem consequence (j w : Bool) :
    ((words.drop 12).take 8 = ["וַוי", "לָרְשָׁעִים", "שֶׁמַּגִּיעַ", "אֲלֵיהֶם", "כְּמַעֲשֶׂה", "הַצַּדִּיקִים", "בָּעוֹלָם", "הַזֶּה."]) ∧
    (verdict1785 j w = some .fortunate ↔ verdict1785 (!j) (!w) = some .woe) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases w <;> decide

end Talmud.ReversedFortunesInThisWorld
