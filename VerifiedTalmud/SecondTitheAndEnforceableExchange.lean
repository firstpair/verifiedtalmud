import VerifiedTalmud.Catalog
/-! 1:1:9. Compare the two forms of giving wine with a possible enforceable counterclaim. Fix the absence of an enforceable claim as in the explanation of the ambiguous offer. -/
namespace Talmud.SecondTitheAndEnforceableExchange
open Catalog

def words : List String := ["תְּנָן", "לֹא", "יֹאמַר", "אָדָם", "לַחֲבֵירוֹ", "בִּירוּשָׁלֵם", "הָא", "לָךְ", "יַיִן", "וְתֵן", "לִי", "שֶׁמֶן.", "הָא", "לָךְ", "שֶׁמֶן", "וְתֵן", "לִי", "יַיִן.", "אֲבָל", "אוֹמֵר", "לוֹ", "הָא", "לָךְ", "יַיִן", "שֶׁאֵין", "לָךְ", "יַיִן", "הָא", "לָךְ", "שֶׁמֶן", "שֶׁאֵין", "לָךְ", "שֶׁמֶן.", "הָא", "לָךְ", "יַיִן", "שֶׁאֵין", "לִי", "שֶׁמֶן", "הֲווֹן", "בָּעֵיי", "מֵימַר", "אָסוּר.", "אַשְׁכַּח", "תַּנֵּי", "מוּתָּר.", "וְאֵינוֹ", "אָסוּר", "מִשּׁוּם", "חֲלִיפִּין.", "מִכֵּיוָן", "שֶׁאֵינוֹ", "יָכוֹל", "לְהוֹצִיאוֹ", "מִמֶּנּוּ", "בְּדִין", "אֵין", "אֵילּוּ", "חֲלִיפִּין.", "וְלֵיידָא", "מִילָּא", "אָמַר", "הָא", "לָךְ", "יַיִן", "שֶׁאֵין", "לִי", "שֶׁמֶן.", "דְּאִילּוּ", "הֲוָה", "לִי", "מְשַׁח", "הֲוִינָא", "מִיתַּן", "לָךְ."]

abbrev exchange (demands enforceable : Bool) := demands && enforceable

theorem textualCase (e : Bool) :
    ((words.drop 1).take 11 = ["לֹא", "יֹאמַר", "אָדָם", "לַחֲבֵירוֹ", "בִּירוּשָׁלֵם", "הָא", "לָךְ", "יַיִן", "וְתֵן", "לִי", "שֶׁמֶן."] ∧
     (words.drop 18).take 9 = ["אֲבָל", "אוֹמֵר", "לוֹ", "הָא", "לָךְ", "יַיִן", "שֶׁאֵין", "לָךְ", "יַיִן"]) ∧
    (exchange true e ≠ exchange false e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (d : Bool) :
    ((words.drop 43).take 3 = ["אַשְׁכַּח", "תַּנֵּי", "מוּתָּר."] ∧
     (words.drop 50).take 9 = ["מִכֵּיוָן", "שֶׁאֵינוֹ", "יָכוֹל", "לְהוֹצִיאוֹ", "מִמֶּנּוּ", "בְּדִין", "אֵין", "אֵילּוּ", "חֲלִיפִּין."]) ∧
    (exchange d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SecondTitheAndEnforceableExchange
