import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.ThreeWaivers
/-! 4:2:1. Restrict the cases to refusal by the woman, prevention by her husband, or death before the test. Neither flag represents her refusal. If the husband already stopped the process, treat that case as settled. The Jerusalem discussion following the husband’s refusal gives warning, son, elder. The initial report in Babylonian Sotah 25a places the elder second. Use Zeira’s Jerusalem association as the cross-reference, preserving the difference between speaking in the people’s name and being one of them. Apply the objection reported in Babylonian Sotah to the Jerusalem order as a comparison. Excluding the elder produces exactly the two cases those colleagues accepted. Removing the third entry of the Babylonian list would remove the son. The Jerusalem report itself gives all three. -/
namespace Talmud.TheThreeReportsFromJerusalem
open Catalog

def words : List String := ["משנה:", "וְאֵילּוּ", "לֹא", "שׁוֹתוֹת", "וְלֹא", "נוֹטְלוֹת", "כְּתוּבָּה.", "הָאוֹמֶרֶת", "טְמֵיאָה", "אֲנִי", "לָךְ", "וְשֶׁבָּאוּ", "לָהּ", "עֵדִים", "שֶׁהִיא", "טְמֵיאָה", "הָאוֹמֶרֶת", "אֵינִי", "שׁוֹתָה", "וְאָמַר", "בַּעֲלָהּ", "אֵינִי", "מַשְׁקֶה", "וְשֶׁבַּעֲלָהּ", "בָּעֲלָהּ", "בַּדֶּרֶךְ", "נוֹטֶלֶת", "כְּתוּבָּה", "וְלֹא", "שׁוֹתָה.", "מֵתוּ", "בַּעֲלֵיהֶן", "עַד", "שֶׁלֹּא", "יִשְׁתּוּ", "בֵּית", "שַׁמַּי", "אוֹמְרִים", "נוֹטְלוֹת", "כְּתוּבָּה", "וְלֹא", "שׁוֹתוֹת", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "לֹא", "שׁוֹתוֹת", "וְלֹא", "נוֹטְלוֹת", "כְּתוּבָּה."]
def context4s2p2 : List String := ["הלכה:", "אֵילּוּ", "לֹא", "שׁוֹתוֹת", "וְלֹא", "נוֹטְלוֹת", "כְּתוּבָּה.", "הָאוֹמֶרֶת", "טְמֵיאָה", "אֲנִי", "לָךְ", "כול׳.", "אָמַר", "רִבִּי", "יֹאשִׁיָּה.", "סָח", "לִי", "זְעִירָא", "מִשּׁוּם", "אַנְשֵׁי", "יְרוּשָׁלֵם.", "שְׁלֹשָׁה", "הֵן", "שֶׁאִם", "בִּקְּשׁוּ", "לִמְחוֹל", "מוֹחֲלִין", "לָהֶן", "וְאֵילּוּ", "הֵן.", "סוֹטָה", "וּבֶן", "סוֹרֵר", "וּמוֹרֶה", "וְזָקֵן", "מַמְרָא", "כול׳."]


def collects (husbandStopped husbandDied shammai : Bool) :=
  husbandStopped || (husbandDied && shammai)
def jerusalem : List ThreeWaivers.Case := [.warning,.son,.elder]

def inPassage (p : Person) : Bool :=
  if p = «house-of-shammai» then decide ((words.drop 35).take 3 = ["בֵּית", "שַׁמַּי", "אוֹמְרִים"]) else
  if p = «house-of-hillel» then decide ((words.drop 42).take 3 = ["וּבֵית", "הִלֵּל", "אוֹמְרִים"]) else
  if p = «rabbi-yoshiah» then decide ((context4s2p2.drop 12).take 3 = ["אָמַר", "רִבִּי", "יֹאשִׁיָּה."]) else
  if p = «zeira-of-jerusalem» then decide ((context4s2p2.drop 15).take 6 = ["סָח", "לִי", "זְעִירָא", "מִשּׁוּם", "אַנְשֵׁי", "יְרוּשָׁלֵם."]) else
  false

theorem noDrink (h d : Bool) :
    (inPassage «house-of-shammai» = true ∧
     inPassage «house-of-hillel» = true ∧
     (words.drop 19).take 11 = ["וְאָמַר", "בַּעֲלָהּ", "אֵינִי", "מַשְׁקֶה", "וְשֶׁבַּעֲלָהּ", "בָּעֲלָהּ", "בַּדֶּרֶךְ", "נוֹטֶלֶת", "כְּתוּבָּה", "וְלֹא", "שׁוֹתָה."] ∧
     (words.drop 30).take 5 = ["מֵתוּ", "בַּעֲלֵיהֶן", "עַד", "שֶׁלֹּא", "יִשְׁתּוּ"] ∧
     (words.drop 38).take 4 = ["נוֹטְלוֹת", "כְּתוּבָּה", "וְלֹא", "שׁוֹתוֹת"] ∧
     (words.drop 45).take 5 = ["לֹא", "שׁוֹתוֹת", "וְלֹא", "נוֹטְלוֹת", "כְּתוּבָּה."]) ∧
    (collects h d true ≠ collects h d false ↔ h = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

theorem sameThree :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «zeira-of-jerusalem» = true ∧
     (context4s2p2.drop 21).take 7 = ["שְׁלֹשָׁה", "הֵן", "שֶׁאִם", "בִּקְּשׁוּ", "לִמְחוֹל", "מוֹחֲלִין", "לָהֶן"] ∧
     (context4s2p2.drop 30).take 7 = ["סוֹטָה", "וּבֶן", "סוֹרֵר", "וּמוֹרֶה", "וְזָקֵן", "מַמְרָא", "כול׳."] ∧
     (words.drop 19).take 4 = ["וְאָמַר", "בַּעֲלָהּ", "אֵינִי", "מַשְׁקֶה"]) ∧
    (jerusalem ≠ ThreeWaivers.initial «rabbi-yoshiah» ∧ jerusalem.Perm (ThreeWaivers.initial «rabbi-yoshiah»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  change [ThreeWaivers.Case.warning, .son, .elder].Perm [.warning, .elder, .son]
  exact List.Perm.cons _ (List.Perm.swap _ _ _)

theorem whichItemWasDisputed :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «zeira-of-jerusalem» = true ∧
     (context4s2p2.drop 21).take 7 = ["שְׁלֹשָׁה", "הֵן", "שֶׁאִם", "בִּקְּשׁוּ", "לִמְחוֹל", "מוֹחֲלִין", "לָהֶן"] ∧
     (context4s2p2.drop 30).take 7 = ["סוֹטָה", "וּבֶן", "סוֹרֵר", "וּמוֹרֶה", "וְזָקֵן", "מַמְרָא", "כול׳."] ∧
     (words.drop 19).take 4 = ["וְאָמַר", "בַּעֲלָהּ", "אֵינִי", "מַשְׁקֶה"]) ∧
    (jerusalem.filter (· != .elder) = ThreeWaivers.accepted «rabbi-yoshiah» ∧ (ThreeWaivers.initial «rabbi-yoshiah»).take 2 ≠ ThreeWaivers.accepted «rabbi-yoshiah» ∧ jerusalem.take 2 = ThreeWaivers.accepted «rabbi-yoshiah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheThreeReportsFromJerusalem
