import VerifiedTalmud.Catalog
/-! 4:2:6. In Rabbi Meir’s two cases, liability for another person eating tracks redemption. Eating by the person who spoke does not distinguish the cases. Following Rabbi Yona’s students, compare a personal ban limited to eating with one covering all use. For the speaker, only use without eating separates these models. -/
namespace Talmud.MeirLoafRedemption
open Catalog

def words : List String := ["מָאן", "תַּנָּא", "תִּפּוֹל", "הֲנָיָיה", "לְהֶקְדֵּשׁ.", "רִבִּי", "מֵאִיר.", "דְּרִבִּי", "מֵאִיר", "אוֹמֵר.", "מוֹעֲלִין", "בְּאִיסָּרוֹת.", "רִבִּי", "בּוּן", "בַּר", "חִיָיה", "בָּעֵי.", "נָדַר", "מִן", "כִּכָּר", "מָהוּ", "לְחַמֵּם", "בּוֹ", "אֶת", "יָדָיו.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "אָמַר.", "כִּכַּר", "זוֹ", "הֶקְדֵּשׁ.", "אֲכָלוֹ", "בֵּין", "הוּא", "בֵין", "אַחֵר", "מָעַל.", "לְפִיכָךְ", "יֵשׁ", "לוֹ", "פִדְיוֹן.", "אִם", "אָמַר.", "הֲרֵי", "הוּא", "עָלַי.", "אֲכָלוֹ", "מָעַל", "בּוֹ", "בְטוֹבַת", "הֲנָיָיה.", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "אֲחֵרִים", "לֹא", "מָעֲלוּ.", "לְפִיכָךְ", "אֵין", "לוֹ", "פִדְיוֹן.", "לֹא", "אָמַר", "אֶלָּא", "אֲכָלוֹ.", "הָא", "לְחַמֵּם", "בּוֹ", "אֶת", "יָדָיו", "מוּתָּר.", "תַּלְמִידוֹהִי", "דְּרִבִּי", "יוֹנָה", "בְשֵׁם", "רִבִּי", "בּוּן", "בַּר", "חִיָיה.", "כֵּינִי", "בָאוֹמֵר.", "לֹא", "אוֹכְלֵינוּ", "וְלֹא", "אֶטְעָמֶנּוּ.", "לֹא", "אֲסָרוֹ", "עָלָיו", "אֶלָּא", "לַאֲכִילָה.", "עַד", "כְּדוֹן", "צְרִיכָה", "נָדַר", "מִן", "הַכִּכָּר", "מָהוּ", "לְחַמֵּם", "בּוֹ", "אֶת", "יָדָיו."]

def misuse (general self eats : Bool) := eats && (general || self)
def redeem (general : Bool) := general

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 5).take 2 = ["רִבִּי", "מֵאִיר."]) else
  if p = «rabbi-yonah» then decide ((words.drop 73).take 2 = ["דְּרִבִּי", "יוֹנָה"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 29).take 13 = ["כִּכַּר", "זוֹ", "הֶקְדֵּשׁ.", "אֲכָלוֹ", "בֵּין", "הוּא", "בֵין", "אַחֵר", "מָעַל.", "לְפִיכָךְ", "יֵשׁ", "לוֹ", "פִדְיוֹן."] ∧
     (words.drop 55).take 7 = ["אֲחֵרִים", "לֹא", "מָעֲלוּ.", "לְפִיכָךְ", "אֵין", "לוֹ", "פִדְיוֹן."]) ∧
    (misuse g false true = redeem g ∧ misuse g true true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (eats otherUse : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 72).take 8 = ["תַּלְמִידוֹהִי", "דְּרִבִּי", "יוֹנָה", "בְשֵׁם", "רִבִּי", "בּוּן", "בַּר", "חִיָיה."] ∧
     (words.drop 86).take 5 = ["לֹא", "אֲסָרוֹ", "עָלָיו", "אֶלָּא", "לַאֲכִילָה."] ∧
     (words.drop 91).take 11 = ["עַד", "כְּדוֹן", "צְרִיכָה", "נָדַר", "מִן", "הַכִּכָּר", "מָהוּ", "לְחַמֵּם", "בּוֹ", "אֶת", "יָדָיו."]) ∧
    (misuse false true eats ≠ (eats || otherUse) ↔ eats = false ∧ otherUse = true) := by
  refine ⟨by decide, ?_⟩
  cases eats <;> cases otherUse <;> decide

end Talmud.MeirLoafRedemption
