import VerifiedTalmud.Catalog
/-! 5:9:10. Rabbi Abba cites Rabbi Ḥiyya’s restriction in reply to the argument from peaceful relations. It reverses the proposed answer precisely when that argument would otherwise allow participation and the restriction applies. If the preliminary answer was permission and the corrected answer is refusal, the specific exclusion must have applied. The general consideration of peace alone cannot explain the reversal. -/
namespace Talmud.WeaversAndTheFestivalObjection
open Catalog

def words : List String := ["גִּירְדָּאִי", "שָׁאַל", "לְרִבִּי", "אִימִּי.", "יוֹם", "מִשְׁתֶּה", "שֶׁלְּגוֹיִם", "מַהוּ.", "וּסְבַר", "מִישְׁרֵי", "לוֹן", "מִן", "הָדָא", "מִפְּנֵי", "דַּרְכֵי", "שָׁלוֹם.", "אָמַר", "לֵיהּ", "רִבִּי", "אַבָּא.", "וְהָתַנִּי", "רִבִּי", "חִיָיה", "יוֹם", "מִשְׁתֶּה", "שֶׁלְּגוֹיִם", "אָסוּר.", "אָמַר", "רִבִּי", "אִימִּי.", "אִילְמָלֵא", "רִבִּי", "אַבָּא", "כְּבָר", "הָיִינוּ", "בָאִין", "לְהַתִּיר", "עֲבוֹדָה", "זָרָה", "שֶׁלָּהֶן.", "וּבָרוּךְ", "שֶׁהִבְדִּילָנוּ", "מֵהֶן."]

def tentative (peace : Bool) := peace
def afterObjection (peace exclusion : Bool) := peace && !exclusion

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 2).take 2 = ["לְרִבִּי", "אִימִּי."]) else
  if p = «rabbi-abba» then decide ((words.drop 18).take 2 = ["רִבִּי", "אַבָּא."]) else
  if p = «rabbi-chiyya» then decide ((words.drop 21).take 2 = ["רִבִּי", "חִיָיה"]) else
  false

theorem textualCase (p x : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 8).take 8 = ["וּסְבַר", "מִישְׁרֵי", "לוֹן", "מִן", "הָדָא", "מִפְּנֵי", "דַּרְכֵי", "שָׁלוֹם."] ∧
     (words.drop 20).take 7 = ["וְהָתַנִּי", "רִבִּי", "חִיָיה", "יוֹם", "מִשְׁתֶּה", "שֶׁלְּגוֹיִם", "אָסוּר."]) ∧
    (tentative p ≠ afterObjection p x ↔ p = true ∧ x = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases x <;> decide

theorem consequence (p x : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 30).take 10 = ["אִילְמָלֵא", "רִבִּי", "אַבָּא", "כְּבָר", "הָיִינוּ", "בָאִין", "לְהַתִּיר", "עֲבוֹדָה", "זָרָה", "שֶׁלָּהֶן."]) ∧
    (tentative p = true → afterObjection p x = false → x = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases x <;> decide

end Talmud.WeaversAndTheFestivalObjection
