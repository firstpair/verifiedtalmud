import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 1:1:27. The flags mark a bill of divorce and the husband’s death. Either one releases her. Rebbi Yose son of Rebbi Bun asks where death does not release; Rebbi Joḥanan bar Marius answers that it refers to a levirate widow. Rebbi Ḥuna derives the release by death from a verse. Rebbi Yose son of Rebbi Bun is the catalog’s rebbi-yose-b-rebbu-abun. -/
namespace Talmud.DeathOfTheFormerHusbandReleases
open Catalog

def words : List String := ["וְקוֹנָה", "אֶת", "עַצְמָהּ", "בְּגֵט.", "דִּכְתִיב", "וְכָתַב", "לָהּ", "סֵפֶר", "כְּרִיתוּת", "וגו׳.", "וּבְמִיתַת", "הַבַּעַל.", "דִּכְתִיב", "אוֹ", "כִי", "יָמוּת", "הָאִישׁ", "הָאַחֲרוֹן.", "עַד", "כְּדוֹן", "מִיתָתוֹ", "שֶׁלָּאַחֲרוֹן.", "מִיתָתוֹ", "שֶׁלָּרִאשׁוֹן.", "מָה", "אִם", "הָאַחֲרוֹן", "שֶׁאֵין", "הֵתֵירוֹ", "הֵיתֵר", "מְרוּבֶּה", "אַתְּ", "אוֹמֵר.", "מִיתָה", "מַתֶּרֶת.", "רִאשׁוֹן", "שֶׁהֵתֵירוֹ", "הֵיתֵר", "מְרוּבֶּה", "אֵינוֹ", "דִין", "שֶׁתְּהֵא", "הַמִּיתָה", "מַתֶּרֶת.", "אָמַר", "רִבִּי", "חוּנָה.", "קִרְיָיה", "אָמַר", "שֶׁהַמִּיתָה", "מַתֶּרֶת.", "דִּכְתִיב", "כִּי", "יֵשְׁבוּ", "אַחִים", "יַחְדָּיו", "וּמֵת", "אַחַד", "מֵהֶם", "וּבֵן", "אֵין", "לוֹ.", "הָא", "אִם", "יֵשׁ", "לוֹ", "בֵּן", "מִיתָה", "מַתֶּרֶת.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "אִם", "אוֹמֵר", "אַתְּ", "שֶׁאֵין", "מִיתָה", "מַתֶּרֶת", "מְנָן", "אֲנָן", "מַשְׁכְּחִין", "אַלְמָנָה", "לְכֹהֵן", "גָּדוֹל", "גְּרוּשָׁה", "וַחֲלוּצָה", "לְכֹהֵן", "הֶדְיוֹט.", "אָמַר", "רִבִּי", "יוֹחָנָן", "בַּר", "מַרְיָיה.", "תִּיפְתָּר", "בִּיבָמָה."]

abbrev autonomous (divorce husbandDied : Bool) : Bool := divorce || husbandDied
abbrev explainer : Person := «rebbi-johanan-b-marius»

def inPassage (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((words.drop 45).take 2 = ["רִבִּי", "חוּנָה."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 70).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  if p = «rebbi-johanan-b-marius» then decide ((words.drop 91).take 4 = ["רִבִּי", "יוֹחָנָן", "בַּר", "מַרְיָיה."]) else
  false

theorem textualCase (d m : Bool) :
    (inPassage «rebbi-huna» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rebbi-johanan-b-marius» = true ∧
     (words.drop 0).take 4 = ["וְקוֹנָה", "אֶת", "עַצְמָהּ", "בְּגֵט."]) ∧
    (autonomous d m = true ↔ d = true ∨ m = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

theorem consequence  :
    (inPassage «rebbi-huna» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rebbi-johanan-b-marius» = true ∧
     (words.drop 95).take 2 = ["תִּיפְתָּר", "בִּיבָמָה."]) ∧
    (explainer = «rebbi-johanan-b-marius» ∧ autonomous false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeathOfTheFormerHusbandReleases
