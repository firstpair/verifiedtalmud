import VerifiedTalmud.Catalog
/-! 4:4:1. Thinning removes one or two trees; leveling removes three side by side. The first flag takes the House of Hillel’s view, the second marks thinning in one’s own field. Leveling must be cut off on every view. -/
namespace Talmud.ThinningOliveTrees
open Catalog

def words : List String := ["משנה:", "הַמֵּידַל", "בַּזֵּיתִים", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "יִגּוֹם.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "יְשָׁרֵשׁ.", "וּמוֹדִים", "בְּמַחֲלִיק", "עַד", "שֶׁיִּגּוֹם.", "וְאֵי", "זֶהוּ", "הַמֵּידַל", "אֶחָד", "אוֹ", "שְׁנַיִם.", "הַמַּחֲלִיק", "שְׁלֹשָׁה", "זֶה", "בְצַד", "זֶה.", "בְּמַה", "דְבָרִים", "אֲמוּרִים", "מִתּוֹךְ", "שֶׁלּוֹ.", "אֲבָל", "מִתּוֹךְ", "שֶׁל", "חֲבֵירוֹ", "אַף", "הַמַּחֲלִיק", "יְשָׁרֵשׁ.", "הַמַּבְקִיעַ", "בַּזֵּיתִים", "לֹא", "יְחַפֵּהוּ", "בֶּעָפָר.", "אֲבָל", "מְכַסֵּהוּ", "בָּאֲבָנִים", "אוֹ", "בְקַשׁ.", "הַקּוֹצֵץ", "קוֹרַת", "שִׁקְמָה", "לֹא", "יְחַפֵּהוּ", "בֶּעָפָר.", "אֲבָל", "מְכַסֵּהוּ", "בָּאֲבָנִים", "אוֹ", "בְּקַשׁ.", "אֵין", "קוֹצְצִין", "בְּתוּלַת", "שִׁקְמָה", "בַּשְּׁבִיעִית.", "מִפְּנֵי", "שֶׁהִיא", "עֲבוֹדָה.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "כְּדַרְכָּהּ", "אָסוּר.", "אֶלָּא", "אוֹ", "מַגְבִּיעַ", "עֲשָׂרָה", "טְפָחִים", "אוֹ", "גוֹמֵם", "מֵעִם", "הָאָרֶץ."]

abbrev isThinning (trees : Nat) : Bool := 1 ≤ trees && trees ≤ 2
abbrev mayUproot (hillel thinning : Bool) := hillel && thinning

theorem textualCase  :
    ((words.drop 18).take 3 = ["אֶחָד", "אוֹ", "שְׁנַיִם."] ∧
     (words.drop 21).take 5 = ["הַמַּחֲלִיק", "שְׁלֹשָׁה", "זֶה", "בְצַד", "זֶה."]) ∧
    (isThinning 2 = true ∧ isThinning 1 = true ∧ isThinning 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    ((words.drop 7).take 4 = ["וּבֵית", "הִלֵּל", "אוֹמְרִים", "יְשָׁרֵשׁ."] ∧
     (words.drop 11).take 4 = ["וּמוֹדִים", "בְּמַחֲלִיק", "עַד", "שֶׁיִּגּוֹם."]) ∧
    (mayUproot true true = true ∧ mayUproot h false = false ∧ mayUproot false true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ThinningOliveTrees
