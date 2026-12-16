import VerifiedTalmud.Catalog
/-! 3:8:5–6. Future refusal to testify is distinguished from denial of present knowledge. The oath pair precedes four analogies concerning Sabbath offerings, fringes, levirate marriage and inheritance. -/
namespace Talmud.WitnessKnowledgeAndFutureRefusal
open Catalog

def paragraph5 : List String := ["שְׁבוּעָה", "שֶׁאֵין", "אָנוּ", "יוֹדִעִין", "לָךְ", "עֵדוּת.", "לוֹקִין", "מִשֵּׁם", "שְׁבוּעַת", "עֵדוּת.", "שְׁבוּעָה", "שֶׁלֹּא", "נְעִידָךְ.", "לוֹקִין", "מִשֵּׁם", "שְׁבוּעַת", "בִּיטּוּי."]
def paragraph6 : List String := ["שְׁבוּעָה", "שֶׁאוֹכַל", "כִּכָּר", "זוֹ", "כול׳.", "שָׁוְא", "וְשֶׁקֶר", "שְׁנֵיהֶן", "בְּדִיבּוּר", "אֶחָד", "נֶאֶמְרו.", "מַה", "שֶׁאֵין", "אוֹזֶן", "יְכוֹלָה", "לִשְׁמוֹעַ", "ולֹא", "פֶה", "לְדַבֵּר.", "מְחַלְלֶיהָ", "מוֹת", "יוּמָת", "וּבְיוֹם", "הַשַּׁבָּת", "שְׁנֵי", "כְבָשִׂים", "בְּדִיבּוּר", "אֶחָד", "נֶאֶמְרו.", "לֹא", "תִלְבַּשׁ", "שַׁעַטְנֵז", "גְּדִלִים", "תַּעֲשֶׂה", "לָּךְ", "שְׁנֵיהֶן", "בְּדִיבּוּר", "אֶחָד", "נֶאֶמְרו.", "עֶרְוַת", "אֵשֶׁת", "אָחִיךָ", "יְבָמָהּ", "יָבֹא", "עָלֶיהָ", "בְּדִיבּוּר", "אֶחָד", "נֶאֶמְרו.", "וְלֹא", "תִסֹּב", "נַחֲלָה", "וְכָל", "בַּת", "יֹרֶשֶׁת", "נַחֲלָה", "שְׁנֵיהֶן", "בְּדִיבּוּר", "אֶחָד", "נֶאֶמְרו.", "מַה", "שֶׁאֵי", "אֶיפְשַׁר", "לַפֶּה", "לְדַבֵּר", "וְלֹא", "לָאוֹזֶן", "לִשְׁמוֹעַ.", "וְכֵן", "הוּא", "אוֹמֵר", "אַחַת", "דִּבֶּר", "אֱלֹהִים", "שְׁתַּיִם", "זוּ", "שָׁמָעְנוּ.", "וְאוֹמֵר", "הֲלֹוא", "כֹה", "דְבָרִי", "כָּאֵשׁ", "נְאֻם", "יְי."]

def words : List String := paragraph5 ++ paragraph6
abbrev class371 (future : Bool) := if future then "utterance" else "testimony"
abbrev paired371 := ["oaths","Sabbath","fringes","levirate","inheritance"]

theorem textualCase (f : Bool) :
    ((words.drop 0).take 10 = ["שְׁבוּעָה", "שֶׁאֵין", "אָנוּ", "יוֹדִעִין", "לָךְ", "עֵדוּת.", "לוֹקִין", "מִשֵּׁם", "שְׁבוּעַת", "עֵדוּת."] ∧
     (words.drop 10).take 7 = ["שְׁבוּעָה", "שֶׁלֹּא", "נְעִידָךְ.", "לוֹקִין", "מִשֵּׁם", "שְׁבוּעַת", "בִּיטּוּי."]) ∧
    (class371 f = "utterance" ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    ((words.drop 22).take 6 = ["שָׁוְא", "וְשֶׁקֶר", "שְׁנֵיהֶן", "בְּדִיבּוּר", "אֶחָד", "נֶאֶמְרו."] ∧
     (words.drop 87).take 6 = ["אַחַת", "דִּבֶּר", "אֱלֹהִים", "שְׁתַּיִם", "זוּ", "שָׁמָעְנוּ."]) ∧
    (paired371.head? = some "oaths" ∧ paired371.tail.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WitnessKnowledgeAndFutureRefusal
