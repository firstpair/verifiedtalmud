import VerifiedTalmud.Catalog
/-! 1:1:8. Compare capacity to effect marital exit and to redeem dedicated property. The document has the first power and money the second. Neither dominates on both. The text connects entry to exit directly. Under that transfer, granting exit forces entry without comparing redemption powers. -/
namespace Talmud.TheDocumentAfterTheFailedInference
open Catalog

def words : List String := ["בִּשְׁטָר.", "מָה", "אִם", "הַכֶּסֶף", "שֶׁאֵינוֹ", "מוֹצִיא", "הֲרֵי", "הוּא", "מַכְנִיס.", "שְׁטָר", "שֶׁהוּא", "מוֹצִיא", "אֵינוֹ", "דִין", "שֶׁיַּכְנִיס.", "לֹא.", "אִם", "אָמַרְתָּ", "בַּכֶּסֶף", "שֶׁהוּא", "מוֹצִיא", "לְהֶקְדֵּישׁ", "יְדֵי", "פִדְיוֹנוֹ.", "תֹּאמַר", "בִּשְׁטָר", "שֶׁאֵינוֹ", "מוֹצִיא", "לְהֶקְדֵּשׁ", "יְדֵי", "פִדְיוֹנוֹ.", "נִשְׁבַּר", "קַל", "וָחוֹמֶר", "וְחָזַרְתָּה", "לַמִּקְרָא.", "לְפוּם", "כֵּן", "צָרַךְ", "מֵימַר", "וְכָתַב", "לָהּ", "סֵפֶר", "כְּרִיתוּת", "וְנָתַן", "בְּיָדָהּ", "וְשִׁלְּחָהּ", "מִבֵּיתוֹ", "וְיָצְאָה", "מִבֵּיתוֹ", "וְהָלְכָה", "וְהָיְתָה", "לְאִישׁ", "אַחֵר.", "הִקִּישׁ", "הֲוָויָתָהּ", "לִיצִיאָתָהּ.", "מָה", "יְצִיאָתָהּ", "בִּשְׁטָר", "אַף", "הֲוָיָיתָהּ", "בִּשְׁטָר."]

abbrev atLeast104 (exit redemption : Bool) (otherExit otherRedemption : Bool) := (!otherExit || exit) && (!otherRedemption || redemption)
abbrev analogy104 (exit entry : Bool) := !exit || entry

theorem textualCase  :
    ((words.drop 3).take 6 = ["הַכֶּסֶף", "שֶׁאֵינוֹ", "מוֹצִיא", "הֲרֵי", "הוּא", "מַכְנִיס."] ∧
     (words.drop 9).take 3 = ["שְׁטָר", "שֶׁהוּא", "מוֹצִיא"] ∧
     (words.drop 18).take 6 = ["בַּכֶּסֶף", "שֶׁהוּא", "מוֹצִיא", "לְהֶקְדֵּישׁ", "יְדֵי", "פִדְיוֹנוֹ."] ∧
     (words.drop 25).take 6 = ["בִּשְׁטָר", "שֶׁאֵינוֹ", "מוֹצִיא", "לְהֶקְדֵּשׁ", "יְדֵי", "פִדְיוֹנוֹ."] ∧
     (words.drop 31).take 3 = ["נִשְׁבַּר", "קַל", "וָחוֹמֶר"]) ∧
    (atLeast104 true false false true = false ∧ atLeast104 false true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (entry : Bool) :
    ((words.drop 34).take 2 = ["וְחָזַרְתָּה", "לַמִּקְרָא."] ∧
     (words.drop 54).take 9 = ["הִקִּישׁ", "הֲוָויָתָהּ", "לִיצִיאָתָהּ.", "מָה", "יְצִיאָתָהּ", "בִּשְׁטָר", "אַף", "הֲוָיָיתָהּ", "בִּשְׁטָר."]) ∧
    (analogy104 true entry = true ↔ entry = true) := by
  refine ⟨by decide, ?_⟩
  cases entry <;> decide

end Talmud.TheDocumentAfterTheFailedInference
