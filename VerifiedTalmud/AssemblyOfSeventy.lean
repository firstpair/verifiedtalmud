import VerifiedTalmud.Catalog
/-! 10:1:23. The verse gives seventy elders. Adding one presiding member is an assumption from outside this paragraph. A true flag marks the situation he describes for himself and a false one the situation he calls now. -/
namespace Talmud.AssemblyOfSeventy
open Catalog

def words : List String := ["בַּעֲלֵי", "אֲסוּפּוֹת.", "אֵין", "אֲסוּפוֹת", "אֶלָּא", "סַנְהֶדְרִין.", "כְּמַה", "דְתֵימַר", "אֶסְפָה", "לִּי", "שִׁבְעִים", "אִישׁ", "מִזִּקְנֵי", "יִשְׂרָאֵל.", "דָּבָר", "אַחֵר.", "בַּעֲלֵי", "אֲסוּפּוֹת.", "שֶׁנֶּאֱמָרִים", "בָּאֲסֵיפָה.", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "אִם", "יֹאמַר", "לִי", "אָדָם", "שֶׁיֵּשׁ", "דִּבְרֵי", "הָיָּמִים", "בְּבָבֶל", "הֲרֵי", "אֲנִי", "הוֹלֵךְ", "וּמֵבִיאוֹ", "מִשָּׁם.", "וְעַכְשָׁיו", "אִם", "מִתְכַּנְּסִין", "הֵם", "כָּל", "רַבּוֹתֵינוּ", "אֵין", "הֵן", "יְכוֹלִין", "לְהָבִיאוֹ", "מִשָּׁם."]

abbrev fetched (earlier : Bool) := earlier

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 22).take 3 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 8).take 6 = ["אֶסְפָה", "לִּי", "שִׁבְעִים", "אִישׁ", "מִזִּקְנֵי", "יִשְׂרָאֵל."]) ∧
    (n = 70 → n + 1 = 71) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 38).take 11 = ["וְעַכְשָׁיו", "אִם", "מִתְכַּנְּסִין", "הֵם", "כָּל", "רַבּוֹתֵינוּ", "אֵין", "הֵן", "יְכוֹלִין", "לְהָבִיאוֹ", "מִשָּׁם."]) ∧
    (fetched a ≠ fetched b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AssemblyOfSeventy
