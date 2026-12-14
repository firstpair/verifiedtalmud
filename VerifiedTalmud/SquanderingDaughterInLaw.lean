import VerifiedTalmud.Catalog
/-! 10:9:2. Rabbi Aḥa requires the vow and Rabbi Yose does not. Rabbi Aḥa is left unlinked, and Rabbi Yose is taken as the Jerusalem amora. The flags mark remarriage and the conversion of the property into movables, the two points raised in the exchange. -/
namespace Talmud.SquanderingDaughterInLaw
open Catalog

def words : List String := ["הלכה:", "כְּיוֹצֵא", "בוֹ", "הָיָה", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "כול׳.", "חָמוֹי", "דִבְרַתֵּיהּ", "דְּרִבִּי", "חַגַּיי", "הֲוָה", "עֲרָבָא", "בְּפוֹרְנָהּ", "דִּבְרַתֵּיהּ", "דְּרִבִּי", "חַגַּיי", "וַהֲוָה", "מְבַזְבְּזָה", "בְנִכְסַיָיא.", "אֲתַא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "אָחָא.", "אָמַר.", "צָרִיךְ", "לְהַדִּיר", "הֲנָיָיה.", "אָמַר", "רִבִּי", "יוֹסֵי.", "אֵין", "צָרִיךְ", "לְהַדִּיר", "הֲנָיָיה.", "אָמְרִין", "חֲבֵרַיָיה", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "וּמַה", "אִילּוּ", "דְּיַחְזוֹר", "וְיִסְבִּינָהּ", "לֵית", "מָרֵי", "חוֹבָה", "אֲתִי", "וְטָרִף.", "אֲמַר.", "דְּלָא", "יַחְזוֹר.", "וְיַעַבְדִּינוֹן", "מִטַּלְטְלִין", "אוֹ", "פָּרָאפֶרְנוֹן", "וְלָא", "מַשְׁכַּח", "מָרֵי", "חוֹבָא", "מַה", "מִתְפַּס.", "וּנְפַק", "עוֹבְדָא", "כְרִבִּי", "אָחָא."]

abbrev creditorSeizes (remarries movables : Bool) := remarries && !movables

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 12).take 1 = ["חַגַּיי"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 32).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (a y : Nat) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 28).take 3 = ["צָרִיךְ", "לְהַדִּיר", "הֲנָיָיה."] ∧
     (words.drop 34).take 4 = ["אֵין", "צָרִיךְ", "לְהַדִּיר", "הֲנָיָיה."]) ∧
    (a = 1 → y = 1 → a + y = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r m : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 47).take 5 = ["לֵית", "מָרֵי", "חוֹבָה", "אֲתִי", "וְטָרִף."]) ∧
    (creditorSeizes r m = true ↔ r = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases m <;> decide

end Talmud.SquanderingDaughterInLaw
