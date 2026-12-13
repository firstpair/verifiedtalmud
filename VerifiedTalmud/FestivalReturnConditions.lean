import VerifiedTalmud.Catalog
/-! 1:5:4. Combining the qualifications following Shmuel’s objection and the report in Rabbi Yoḥanan’s name, permission remains only for incomplete replacement without another entrance. Under Rabbi Yose son of Rabbi Bun’s qualification, the presence of a door changes the combined test only for incomplete replacement. -/
namespace Talmud.FestivalReturnConditions
open Catalog

def words : List String := ["שְׁמוּאֵל", "אָמַר.", "הַמְּלָחֵם", "אֵת", "הַתְּרִיסִין", "בְּיוֹם", "טוֹב", "חַיָיב", "מִשּׁוּם", "בּוֹנֶה.", "וְקַשְׁיָא.", "דָּבָר", "שֶׁאִילּוּ", "עֲשָׂאוֹ", "בַּשַּׁבָּת", "חַיָיב", "חַטָּאת.", "בֵּית", "הִלֵּל", "מַתִּירִין", "אַף", "לְהַחֲזִיר.", "רִבִּי", "חֲנַנְיָה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "הִתִּירוּ", "סוֹפוֹ", "מִפְּנֵי", "תְחִילָּתוֹ.", "שֶׁאִם", "אוֹמֵר", "אַתְּ", "לוֹ", "שֶׁלֹּא", "יַחֲזִיר", "אַף", "הוּא", "אֵינוֹ", "פּוֹתֵחַ.", "וְלֹא", "יִפְתַּח.", "אַף", "הוּא", "מְמָעֵט", "בְּשִׂמְחַת", "יוֹם", "טוֹב.", "אָמַר", "רִבִּי", "אָחָא.", "מַחֲזִיר.", "וּבִלְבַד", "שֶׁלֹּא", "יַחֲזִיר", "כָּל", "צוֹרְכוֹ.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "בְּשֶׁאֵין", "שָׁם", "פֶּתַח.", "אֲבָל", "יֵשׁ", "שָׁם", "פֶּתַח", "מִשְׁתַּמֵּשׁ", "דֶּרֶךְ", "הַפֶּתַח."]

def restore (otherDoor full : Bool) := !otherDoor && !full

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["שְׁמוּאֵל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 25).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 59).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (d f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 27).take 4 = ["הִתִּירוּ", "סוֹפוֹ", "מִפְּנֵי", "תְחִילָּתוֹ."] ∧
     (words.drop 53).take 5 = ["וּבִלְבַד", "שֶׁלֹּא", "יַחֲזִיר", "כָּל", "צוֹרְכוֹ."] ∧
     (words.drop 63).take 3 = ["בְּשֶׁאֵין", "שָׁם", "פֶּתַח."]) ∧
    (restore d f = true ↔ d = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 31).take 10 = ["שֶׁאִם", "אוֹמֵר", "אַתְּ", "לוֹ", "שֶׁלֹּא", "יַחֲזִיר", "אַף", "הוּא", "אֵינוֹ", "פּוֹתֵחַ."] ∧
     (words.drop 66).take 7 = ["אֲבָל", "יֵשׁ", "שָׁם", "פֶּתַח", "מִשְׁתַּמֵּשׁ", "דֶּרֶךְ", "הַפֶּתַח."]) ∧
    (restore true f ≠ restore false f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FestivalReturnConditions
