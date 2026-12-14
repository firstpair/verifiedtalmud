import VerifiedTalmud.Catalog
/-! 3:3:2. The first flag says the synagogue belongs to the public; the second that it stands built. The ruling of the Mishnah for a ruined synagogue is said of a private one; a public one is forbidden even when built. Rebbi Ḥiyya bar Ba is taken as Rabbi Ḥiyya bar Abba. Women who spread their clothes in the airspace of the study hall. -/
namespace Talmud.WomenHangingClothesInTheStudyHall
open Catalog

def words : List String := ["הלכה:", "הָדָא", "דְאַתְּ", "אָמַר", "בְּבֵית", "הַכְּנֶסֶת", "שֶׁלְיָחִיד.", "אֲבָל", "בְּבֵית", "הַכְּנֶסֶת", "שֶׁלְרַבִּים", "אֶפִילוּ", "בָּנוּי", "אָסוּר.", "אָמַר", "רִבִּי", "חִיָיה", "בַּר", "בָּא.", "רִבִּי", "יוֹחָנָן", "מֵיקַל", "לַנַּשְׁיָיא", "דְּשָׁטְחָן", "בִּגְדֵּיהוֹן", "עַל", "אֲוִירָא", "דְּבֵי", "מִדְרָשָׁא."]

abbrev forbiddenUse (isPublic isBuilt : Bool) := isPublic || !isBuilt
abbrev cursesThem (inStudyHall hangsClothes : Bool) := inStudyHall && hangsClothes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 14).take 5 = ["אָמַר", "רִבִּי", "חִיָיה", "בַּר", "בָּא."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 3 = ["רִבִּי", "יוֹחָנָן", "מֵיקַל"]) else
  false

theorem textualCase (p b : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 7 = ["אֲבָל", "בְּבֵית", "הַכְּנֶסֶת", "שֶׁלְרַבִּים", "אֶפִילוּ", "בָּנוּי", "אָסוּר."]) ∧
    (forbiddenUse true b = true ∧ forbiddenUse p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 10 = ["רִבִּי", "יוֹחָנָן", "מֵיקַל", "לַנַּשְׁיָיא", "דְּשָׁטְחָן", "בִּגְדֵּיהוֹן", "עַל", "אֲוִירָא", "דְּבֵי", "מִדְרָשָׁא."]) ∧
    (cursesThem true h = h ∧ cursesThem false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WomenHangingClothesInTheStudyHall
