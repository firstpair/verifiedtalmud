import VerifiedTalmud.Catalog
/-! 3:5:2–3. On the supplied reading tearing the notes is an alternative to breaking the stones. Verification and full repentance remain required. Even granting every external step for the player and the bettor, both lists still require full repentance. -/
namespace Talmud.TwoFormsOfCompleteRepentance
open Catalog

def paragraph2 : List String := ["הלכה:", "אֵילּוּ", "הֵן", "הַפְּסוּלִין.", "הַמְשַׂחֵק", "בַּקּוּבְיָא", "כול׳.", "הַמְשַׂחֵק", "בַּקּוּבְיָא", "זֶה", "הַמְשַׂחֵק", "בִּפְסֵיפָסִין.", "אֶחָד", "הַמְשַׂחֵק", "בִּפְשֵׂיפָשִׂין", "וְאֶחָד", "הַמְשַׂחֵק", "בִּקְלִיפֵּי", "אֱגוֹזִים", "וְרִימוֹנִים", "לְעוֹלָם", "אֵין", "מְקַבְּלִין", "אוֹתָן", "עַד", "שֶׁיְּשַׁבֵּר", "פְּסֵיפָסָיו", "אוֹ", "יִקְרַע", "שְׁטָרוֹתָיו", "וְיִבָּדֵק", "וְיַחְזְרוּ", "בָהֶן", "חֲזָרָה", "גְמוּרָה."]
def paragraph3 : List String := ["וּמַפְרִיחֵי", "יוֹנִים.", "אֶחָד", "הַמַּמְרֶה", "יוֹנִים", "וְאֶחָד", "הַמַּמְרֶה", "שְׁאָר", "בְּהֵמָה", "חַיָּה", "וָעוֹף", "אֵין", "מְקַבְּלִין", "אוֹתָן", "עַד", "שֶׁיְּשַׁבְּרוּ", "פְגִימָיו", "וְיַחְזְרוּ", "בָהֶן", "חֲזָרָה", "גְמוּרָה."]

def words : List String := paragraph2 ++ paragraph3
abbrev dice414 (broken torn checked repented : Bool) := (broken || torn) && checked && repented
abbrev racing414 (broken repented : Bool) := broken && repented

theorem textualCase (t c r : Bool) :
    ((words.drop 24).take 11 = ["עַד", "שֶׁיְּשַׁבֵּר", "פְּסֵיפָסָיו", "אוֹ", "יִקְרַע", "שְׁטָרוֹתָיו", "וְיִבָּדֵק", "וְיַחְזְרוּ", "בָהֶן", "חֲזָרָה", "גְמוּרָה."]) ∧
    (dice414 false t c r = true ↔ t = true ∧ c = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 49).take 7 = ["עַד", "שֶׁיְּשַׁבְּרוּ", "פְגִימָיו", "וְיַחְזְרוּ", "בָהֶן", "חֲזָרָה", "גְמוּרָה."]) ∧
    (dice414 true true true r = r ∧ racing414 true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoFormsOfCompleteRepentance
