import VerifiedTalmud.Catalog
/-! 1:12:1. Use the ordinary branch for lesser offerings and second tithe. Compare the tests on common hypothetical inputs without assuming a physical layout. In the two settings the later permission is present exactly for Shiloh. Compare this difference with the shared curtain requirement during service. -/
namespace Talmud.ShilohSightAndJerusalemWalls
open Catalog

def words : List String := ["משנה:", "אֵין", "בֵּין", "שִׁילֹה", "לִירוּשָׁלַיִם", "אֶלָּא", "שֶׁבְּשִׁילֹה", "אוֹכְלִין", "קָדָשִׁים", "קַלִּין", "וּמַעֲשֵׂר", "שֵׁנִי", "בְּכָל", "הָרוֹאֶה", "וּבִירוּשָׁלַיִם", "לִפְנִים", "מִן", "הַחוֹמָה.", "וְכָאן", "וְכָאן", "קָדְשֵׁי", "קָדָשִׁים", "נֶאֱכָלִין", "לִפְנִים", "מִן", "הַקְּלָעִים.", "קְדוּשַּׁת", "שִׁילֹה.", "יֵשׁ", "אַחֲרֶיהָ", "הֶיתֵּר", "וּקְדוּשַּׁת", "יְרוּשָׁלַיִם", "אֵין", "אַחֲרֶיהָ", "הֶיתֵּר:"]

abbrev eat1797 (shiloh mostHoly sight wall curtains : Bool) := if mostHoly then curtains else if shiloh then sight else wall

theorem textualCase (h s w c : Bool) :
    ((words.drop 6).take 12 = ["שֶׁבְּשִׁילֹה", "אוֹכְלִין", "קָדָשִׁים", "קַלִּין", "וּמַעֲשֵׂר", "שֵׁנִי", "בְּכָל", "הָרוֹאֶה", "וּבִירוּשָׁלַיִם", "לִפְנִים", "מִן", "הַחוֹמָה."] ∧
     (words.drop 18).take 8 = ["וְכָאן", "וְכָאן", "קָדְשֵׁי", "קָדָשִׁים", "נֶאֱכָלִין", "לִפְנִים", "מִן", "הַקְּלָעִים."]) ∧
    (eat1797 true h s w c ≠ eat1797 false h s w c ↔ h = false ∧ s ≠ w) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> cases w <;> cases c <;> decide

theorem consequence (a b s w c : Bool) :
    ((words.drop 18).take 8 = ["וְכָאן", "וְכָאן", "קָדְשֵׁי", "קָדָשִׁים", "נֶאֱכָלִין", "לִפְנִים", "מִן", "הַקְּלָעִים."] ∧
     (words.drop 26).take 10 = ["קְדוּשַּׁת", "שִׁילֹה.", "יֵשׁ", "אַחֲרֶיהָ", "הֶיתֵּר", "וּקְדוּשַּׁת", "יְרוּשָׁלַיִם", "אֵין", "אַחֲרֶיהָ", "הֶיתֵּר:"]) ∧
    ((eat1797 a true s w c = eat1797 b true s w c ∧ a ≠ b) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases s <;> cases w <;> cases c <;> decide

end Talmud.ShilohSightAndJerusalemWalls
