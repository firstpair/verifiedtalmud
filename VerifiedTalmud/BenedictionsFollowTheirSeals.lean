import VerifiedTalmud.Catalog
/-! 1:5:23. The flags mark that the closing seal matches the prayer and that the body matches it. One who said the evening text in the morning but sealed with the morning seal has fulfilled his duty; the seal decides. Rebbi Yose is taken as Rebbi Yose bar Zevida (project convention); the objector, Rebbi Isaac ben Rebbi Eleazar, is left unnamed. The flags mark that a text is a verse and that it is used as a benediction. Only a verse used as a benediction is barred; this verse is recited without serving as one. -/
namespace Talmud.BenedictionsFollowTheirSeals
open Catalog

def words : List String := ["כָּל", "הַבְּרָכוֹת", "אַחַר", "חִיתוּמֵיהֶן", "אֵין", "אוֹמְרִין", "בְּרָכָה", "פָסוּק.", "הָתִיב", "רִבִּי", "יִצְחָק", "בֵּרִבִּי", "אֶלְעָזָר", "קוֹמוֹי", "רִבִּי", "יוֹסֵה", "מִכֵּיוָן", "דְּתֵימַר", "אַחַר", "חִיתוּמֵיהֶן", "אֵין", "אוֹמְרִין", "בְּרָכָה", "פָסוּק.", "אָמְרִין", "חֲכִימֵי", "הָדֵין", "טַלְיָיא", "דְּהוּא", "סָבַר", "מַהוּ", "אַחַר", "חִיתוּמֵיהֶן", "שֶׁאִם", "הָיָה", "עוֹמֵד", "בְּשַׁחֲרִית", "וְשָׁכַח", "וְהִזְכִּיר", "אֶת", "שֶׁל", "עַרְבִית", "וְחָזַר", "וְחָתַם", "בְּשֶׁל", "שַׁחֲרִית", "יָצָא.", "אָמַר", "רִבִּי", "אָחָא", "כָּל", "הַבְּרָכוֹת", "כְּעֵין", "חוֹתְמוֹתֵיהֶן.", "וְאִילֵּין", "דְּאָמְרִין", "צַהֲלִי", "וְרֹנִי", "יוֹשֶׁבֶת", "צִיּוֹן", "וְגוֹמֵר", "אֵין", "בּוֹ", "מִשּׁוּם", "בְּרָכָה", "פָּסוּק."]

abbrev fulfilled (sealMatches bodyMatches : Bool) : Bool := sealMatches || (bodyMatches && sealMatches)
abbrev verseProblem (isVerse asBenediction : Bool) : Bool := isVerse && asBenediction

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 13).take 3 = ["קוֹמוֹי", "רִבִּי", "יוֹסֵה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 37).take 7 = ["וְשָׁכַח", "וְהִזְכִּיר", "אֶת", "שֶׁל", "עַרְבִית", "וְחָזַר", "וְחָתַם"]) ∧
    (fulfilled true false = true ∧ fulfilled false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (v b : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 54).take 6 = ["וְאִילֵּין", "דְּאָמְרִין", "צַהֲלִי", "וְרֹנִי", "יוֹשֶׁבֶת", "צִיּוֹן"]) ∧
    (verseProblem v b = true ↔ v = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases b <;> decide

end Talmud.BenedictionsFollowTheirSeals
