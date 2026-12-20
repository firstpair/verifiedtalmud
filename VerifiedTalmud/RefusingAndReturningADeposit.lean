import VerifiedTalmud.Catalog
/-! 10:9:2. Restrict the return rule to the specified case of a woman’s deposit. Assume no contrary third-party direction. Either living status requires a recipient once the goods have been accepted. Compare the repeated rule in the deposit discussion. The reported death changes the recipient precisely if there is an accepted deposit to return. -/
namespace Talmud.RefusingAndReturningADeposit
open Catalog

def words : List String := ["הלכה:", "אֵין", "לוֹקְחִין", "מִן", "הָרוֹעִים", "כול׳.", "תַּנֵּי.", "אֵין", "מְקַבְּלִין", "פִּקְדוֹנוֹת", "לא", "מִנָּשִׁים", "וְלֹא", "מֵעֲבָדִים", "וְלֹא", "מִקְּטַנִּים.", "קִיבֵּל", "מִן", "הָאִשָּׁה", "יַחֲזִיר", "לָהּ.", "מֵתָה", "יַחֲזִיר", "לְבַעֲלָהּ."]
def context9s7p2 : List String := ["הלכה:", "אֵיכָן", "פִּקְדוֹנִי.", "וְאָמַר", "לוֹ", "אָבַד", "כול׳.", "תַּנֵּי.", "אֵין", "מְקַבְּלִין", "פִּיקָּדוֹן", "מִנָּשִׁים", "וַעֲבָדִים", "וּקְטַנִּים.", "קִיבֵּל", "מֵאִשָּׁה", "יַחֲזִיר", "לָהּ.", "מֵתָה", "יַחֲזִיר", "לְבַעֲלָהּ.", "מֵעֶבֶד", "יַחֲזִיר", "לוֹ.", "וְאִם", "מֵת", "יַחֲזִיר", "לְרַבּוֹ.", "מִקָּטָן", "יַחֲזִיר", "לוֹ.", "מֵת", "יַחֲזִיר", "לְאָבִיו.", "וְעוֹשֶה", "בָהֶן", "סְגוּלָּה.", "וְכוּלָּן", "שֶׁאָמְרוּ", "בִשְׁעַת", "מוֹתָן", "יִינָתְנוּ", "לִפְלוֹנִי", "שֶׁהֵן", "שֶׁלּוֹ.", "יַעֲשֶׂה", "פֵירוּשׁ", "לְפֵירוּשׁוֹ.", "רִבִּי", "זְבִידָא", "בְשֵׁם", "רִבִּי", "בָּא", "בַּר", "מָמָל.", "וּבִלְבַד", "בְּעֵדִים.", "כְּהָדָא", "אִיתַת", "דְּרִבִּי", "בָּא", "בַּר", "חָנָה", "מִי", "דָמְכָא", "אָמְרָה.", "אָהֵן", "קִידּוּשָׁא", "דִבְרַתִּי.", "וְהוּא", "אָמַר.", "לֵית", "הוּא", "אֶלָּא", "דִידִי.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רַב", "אָמַר.", "אֵין", "אָדָם", "מָצוּי", "לְשַׁקֵּר", "בִּשְׁעַת", "מִיתָה."]


inductive ReturnTo where
  | none | depositor | husband
  deriving DecidableEq
def disposition (taken living : Bool) :=
  if !taken then ReturnTo.none else if living then .depositor else .husband

theorem priorRefusal (t l : Bool) :
    ((words.drop 7).take 9 = ["אֵין", "מְקַבְּלִין", "פִּקְדוֹנוֹת", "לא", "מִנָּשִׁים", "וְלֹא", "מֵעֲבָדִים", "וְלֹא", "מִקְּטַנִּים."] ∧
     (words.drop 16).take 5 = ["קִיבֵּל", "מִן", "הָאִשָּׁה", "יַחֲזִיר", "לָהּ."]) ∧
    (disposition t l ≠ .none ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases l <;> decide

theorem parallelRule (t : Bool) :
    ((context9s7p2.drop 14).take 7 = ["קִיבֵּל", "מֵאִשָּׁה", "יַחֲזִיר", "לָהּ.", "מֵתָה", "יַחֲזִיר", "לְבַעֲלָהּ."] ∧
     (words.drop 16).take 8 = ["קִיבֵּל", "מִן", "הָאִשָּׁה", "יַחֲזִיר", "לָהּ.", "מֵתָה", "יַחֲזִיר", "לְבַעֲלָהּ."]) ∧
    (disposition t true ≠ disposition t false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.RefusingAndReturningADeposit
