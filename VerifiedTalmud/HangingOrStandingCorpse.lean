import VerifiedTalmud.Catalog
/-! 9:2:2–3. The flags follow the words “slain” and “fallen.” A strangled body fails the first and a hanging body the second. A true flag marks an individual view of this kind. -/
namespace Talmud.HangingOrStandingCorpse
open Catalog

def paragraph2 : List String := ["הלכה:", "תַּנֵּי.", "רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר.", "נִמְצָא", "חָנוּק", "וְתָלוּי", "בָּאִילָן", "לֹא", "הָיוּ", "עוֹרְפִין.", "אָמַר", "רִבִּי", "יוֹסֵי", "בַּר", "יוּדָה.", "אֵין", "צָריךְ", "לוֹמַר", "חָנוּק", "וְתָלוּי", "בָּאִילָן.", "מְנַיִין", "אֲפִילוּ", "מוּשְׁלָךְ.", "תַּלְמוּד", "לוֹמַר", "נוֹפֵל.", "מַה", "תַלְמוּד", "לוֹמַר", "חָלָל.", "אֶלָּא", "אֲפִילוּ", "הָרוּג", "וְתָלוּי", "בָּאִילָן", "לֹא", "הָיוּ", "עוֹרְפִין."]
def paragraph3 : List String := ["תַּנֵּי", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן.", "נִמְצָא", "עוֹמֵד", "עַל", "מִיטָּתוֹ", "וְהַסַּכִין", "תְּקוּעָה", "בְלִיבּוֹ", "אֵין", "עוֹרְפִין.", "תַּנֵּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי.", "הָיוּ", "עוֹרְפִין.", "דְּהָדָא", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי", "מִן", "אִילֵּין", "דְּהָכִין", "הָכִין.", "דְּאָמַר", "רִבִּי", "יוֹחָנָן.", "כָּל", "אִילֵּין", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי", "מִן", "אִילֵּין", "דְּהָכִין", "הָכִין", "יְחִידִין", "אִינּוּן", "וְלֹא", "סָמְכִין", "עֲלֵיהוֹן."]

def words : List String := paragraph2 ++ paragraph3
abbrev heiferBroken (slain fallen : Bool) := slain && fallen
abbrev reliedOn (individual : Bool) := !individual

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 3 = ["רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר."]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 12).take 5 = ["אָמַר", "רִבִּי", "יוֹסֵי", "בַּר", "יוּדָה."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 42).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 46).take 3 = ["בְּשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 59).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי."]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 7 = ["נִמְצָא", "חָנוּק", "וְתָלוּי", "בָּאִילָן", "לֹא", "הָיוּ", "עוֹרְפִין."]) ∧
    (heiferBroken s f = true ↔ s = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 87).take 5 = ["יְחִידִין", "אִינּוּן", "וְלֹא", "סָמְכִין", "עֲלֵיהוֹן."]) ∧
    (reliedOn i = false ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.HangingOrStandingCorpse
