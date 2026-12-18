import VerifiedTalmud.Catalog
/-! 1:4:1. Track four features of the account. The comparison supplies the gravity of the warning. The venue, discussion of influences and appeal about erasure are stated separately. Hold the venue and gravity fixed. Treat the four examples together as a topic of the address. This tests coverage of the text only. -/
namespace Talmud.TheCourtAndTheWarning
open Catalog

def words : List String := ["משנה:", "הָיוּ", "מַעֲלִין", "אוֹתָהּ", "לְבֵית", "דִּין", "הַגָּדוֹל", "שֶׁבִּירוּשָׁלַםִ", "וּמְאַיְימִין", "עָלֶיהָ", "כְדֶרֶךְ", "שֶׁמְּאַיְימִין", "עַל", "עֵידֵי", "נְפָשׁוֹת", "וְאוֹמְרִין", "לָהּ", "בִּתִי", "הַרְבֶּה", "יַיִן", "עוֹשֶׂה.", "הַרְבֶּה", "שְׂחוֹק", "עוֹשֶה.", "הַרְבֶּה", "יַלְדוּת", "עוֹשָׂה.", "הַרְבֶּה", "שְׁכֵנִים", "הָרָעִים", "עוֹשִׂים.", "אַל", "תַּעֲשִׂי", "לִשְׁמוֹ", "הַגָּדוֹל", "שֶׁנִּכְתַּב", "בִּקְדוּשָּׁה", "שֶׁיִימָּחֶה", "עַל", "הַמַּיִם", "וְאוֹמְרִים", "לְפָנֶיהָ", "דְבָרִים", "שֶׁאֵינָהּ", "כְּדַיי", "לְשָׁמְעָן", "הִיא", "וְכָל", "מִשְׁפַּחַת", "בֵּית", "אָבִיהָ."]

abbrev appeal1821 (court gravity influences erasure : Bool) := court && gravity && influences && erasure
abbrev witnessAnalogy1821 (gravity : Bool) := gravity

theorem textualCase (c g i e : Bool) :
    ((words.drop 4).take 11 = ["לְבֵית", "דִּין", "הַגָּדוֹל", "שֶׁבִּירוּשָׁלַםִ", "וּמְאַיְימִין", "עָלֶיהָ", "כְדֶרֶךְ", "שֶׁמְּאַיְימִין", "עַל", "עֵידֵי", "נְפָשׁוֹת"] ∧
     (words.drop 18).take 3 = ["הַרְבֶּה", "יַיִן", "עוֹשֶׂה."] ∧
     (words.drop 31).take 9 = ["אַל", "תַּעֲשִׂי", "לִשְׁמוֹ", "הַגָּדוֹל", "שֶׁנִּכְתַּב", "בִּקְדוּשָּׁה", "שֶׁיִימָּחֶה", "עַל", "הַמַּיִם"]) ∧
    ((witnessAnalogy1821 g = true ∧ appeal1821 c g i e = false) ↔ g = true ∧ (c = false ∨ i = false ∨ e = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases g <;> cases i <;> cases e <;> decide

theorem consequence (i e : Bool) :
    ((words.drop 18).take 13 = ["הַרְבֶּה", "יַיִן", "עוֹשֶׂה.", "הַרְבֶּה", "שְׂחוֹק", "עוֹשֶה.", "הַרְבֶּה", "יַלְדוּת", "עוֹשָׂה.", "הַרְבֶּה", "שְׁכֵנִים", "הָרָעִים", "עוֹשִׂים."] ∧
     (words.drop 31).take 9 = ["אַל", "תַּעֲשִׂי", "לִשְׁמוֹ", "הַגָּדוֹל", "שֶׁנִּכְתַּב", "בִּקְדוּשָּׁה", "שֶׁיִימָּחֶה", "עַל", "הַמַּיִם"]) ∧
    (appeal1821 true true i e = true ↔ i = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases e <;> decide

end Talmud.TheCourtAndTheWarning
