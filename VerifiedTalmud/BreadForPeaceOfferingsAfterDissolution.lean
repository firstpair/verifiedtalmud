import VerifiedTalmud.Catalog
/-! 4:4:5. Well-being offerings brought after the husband dissolved the vow need no bread. Rebbi Yose here is the Amora; the project identifies him with Rabbi Yose bar Zevida, an assumption. At death the offerings had already become fit to require bread; after dissolution they never did. -/
namespace Talmud.BreadForPeaceOfferingsAfterDissolution
open Catalog

def words : List String := ["תַּנֵּי.", "אֵין", "טְעוּנִין", "לֹא", "לֶחֶם", "וְלֹא", "זְרוֹעַ.", "רִבִּי", "בּוּן", "בַּר", "חִיָיה", "בָּעֵי.", "שְׁלָמִים", "בָּאִין", "לְאַחַר", "מִיתָה.", "(בְּרֵיהּ", "דְּרִבִּי", "שִׁמְעוֹן)", "מָהוּ", "שֶׁיִּטָעֲנוּ", "לֶחֶם.", "חָזַר", "וָמַר.", "וְכֵן", "בַּחַיִים.", "לֹא", "עַל", "הַבַּטָּלָה", "הֵן", "בָּאִין.", "אַתְּ", "אָמַר.", "טְעוּנִין", "לֶחֶם.", "וָכָא", "טְעוּנִין", "לֶחֶם.", "אָמַר", "רִבִּי", "יוֹסֵה.", "פְּשִׁיטָה", "לְרִבִּי", "בּוּן", "בַּר", "חִיָיה", "בִּשְׁלָמִים", "הַבָּאִין", "לְאַחַר", "הֲפָרָה", "שֶׁאֵין", "טְעוּנִין", "לֶחֶם.", "מַה", "בֵין", "מִיתָה", "מַה", "בֵין", "הֲפָרָה.", "מִיתָה", "כְּבָר", "נִרְאוּ", "לְהִיטָּעֵן", "לֶחֶם.", "הֲפָרָה", "לֹא", "נִרְאוּ", "לְהִטָּעֵן", "לֶחֶם.", "תַּנֵּי.", "אָשָׁם", "לְאַחַר", "הֲפָרָה.", "אֵין", "אָשָׁם", "לְאַחַר", "מִיתָה.", "מֵתָה", "אֵין", "אֲשָׁמָהּ", "קָרֵב.", "שֶׁאֵין", "לָךְ", "אָשָׁם", "קָרֵב", "לְאַחַר", "מִיתָה.", "הֵיפֶר", "לָהּ", "אֲשָׁמָהּ", "קָרֵב.", "שֶׁאֵין", "לָךְ", "אָשָׁם", "בָּא", "עַל", "הַבַּטָּלָה", "כָזֶה."]

abbrev needsBread (afterDeath afterDissolution : Bool) := afterDeath && !afterDissolution

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 7).take 4 = ["רִבִּי", "בּוּן", "בַּר", "חִיָיה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 38).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵה."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 41).take 12 = ["פְּשִׁיטָה", "לְרִבִּי", "בּוּן", "בַּר", "חִיָיה", "בִּשְׁלָמִים", "הַבָּאִין", "לְאַחַר", "הֲפָרָה", "שֶׁאֵין", "טְעוּנִין", "לֶחֶם."]) ∧
    (needsBread d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a : Bool) :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 59).take 10 = ["מִיתָה", "כְּבָר", "נִרְאוּ", "לְהִיטָּעֵן", "לֶחֶם.", "הֲפָרָה", "לֹא", "נִרְאוּ", "לְהִטָּעֵן", "לֶחֶם."]) ∧
    (needsBread true a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BreadForPeaceOfferingsAfterDissolution
