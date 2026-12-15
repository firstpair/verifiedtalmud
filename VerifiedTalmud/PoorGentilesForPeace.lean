import VerifiedTalmud.Catalog
/-! 5:9:9. The first flag marks a poor gentile, the second the concern for peaceful relations. Because of that concern one does not hinder them. The flags mark gentile poor and Jewish poor in the town. The town’s charity provides for both, so the gentile poor are supplied whatever the Jewish poor receive. -/
namespace Talmud.PoorGentilesForPeace
open Catalog

def words : List String := ["אֵין", "מְמַחִין", "בְּיַד", "עֲנִיֵּי", "גּוֹיִם", "בַּלֶּקֶט", "וּבַשִּׁכְחָה", "וּבַפֵּיאָה", "מִפְּנֵי", "דַרְכֵי", "שָׁלוֹם.", "תַּנֵּי.", "עִיר", "שֶׁיֵּשׁ", "בָּהּ", "גּוֹיִם", "וְיִשְׂרָאֵל.", "מַעֲמִידִין", "גַּבָּאֵי", "גוֹיִם", "וְגַבָּאֵי", "יִשְׂרָאֵל.", "וְגוֹבִין", "מִשֶּׁלְּגוֹיִם", "וּמִשֶּׁלְּיִשְׂרָאֵל.", "וּמְפָרְנְסִין", "עֲנִיֵּי", "גּוֹיִם", "וַעֲנִיָּי", "יִשְׂרָאֵל.", "וּמְבַקְּרִין", "חוֹלֵי", "גוֹיִם", "וְחוֹלֵי", "יִשְׂרָאֵל.", "וְקוֹבְרִין", "מֵיתֵי", "גּוֹיִם", "וּמֵיתֵי", "יִשְׂרָאֵל.", "וּמְנַחֲמִין", "אֲבֵילֵי", "גּוֹיִם", "וַאֲבֵילֵי", "יִשְׂרָאֵל.", "וּמְכַבְּסִין", "כְּלֵי", "גּוֹיִם", "וּכְלֵי", "יִשְׂרָאֵל", "מִפְּנֵי", "דַּרְכֵי", "שָׁלוֹם."]

abbrev hinder (poorGentile peaceConcern : Bool) : Bool := poorGentile && !peaceConcern
abbrev provide (gentilePoor jewishPoor : Bool) : Bool := gentilePoor || jewishPoor

theorem textualCase (g : Bool) :
    ((words.drop 0).take 5 = ["אֵין", "מְמַחִין", "בְּיַד", "עֲנִיֵּי", "גּוֹיִם"]) ∧
    (hinder g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (j : Bool) :
    ((words.drop 25).take 5 = ["וּמְפָרְנְסִין", "עֲנִיֵּי", "גּוֹיִם", "וַעֲנִיָּי", "יִשְׂרָאֵל."]) ∧
    (provide true j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.PoorGentilesForPeace
