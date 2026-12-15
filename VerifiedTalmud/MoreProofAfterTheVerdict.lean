import VerifiedTalmud.Catalog
/-! 3:11:2. The flags mark that the parties can still add proof and that we follow Rebbi Joḥanan and Reish Lakish. Rebbi Oshaiah says that here, unlike there, they cannot add, so under his view the case is not reopened. Rebbi Oshaiah is Rabbi Oshaya. The flags are as before. Both teach that even here they can add proof, so it may be reopened; under Rebbi Oshaiah it is reopened only where adding is possible. -/
namespace Talmud.MoreProofAfterTheVerdict
open Catalog

def words : List String := ["הלכה:", "כָּל", "זְמַן", "שֶׁהוּא", "מֵבִיא", "רְאָיָה", "כול׳.", "אָמַר", "רִבִּי", "אוֹשַׁעְיָה.", "תַּמָּן", "שֶׁאֶיפְשַׁר", "לָהֶן", "לְהוֹסִיף", "דָּנִין", "אֵילּוּ", "כְנֶגֶד", "אֵילּוּ.", "בְּרַם", "הָכָא", "אֵי", "אֶיפְשַׁר", "לָהֶן", "לְהוֹסִיף.", "רִבִּי", "יוֹחָנָן", "וְרֵישׁ", "לָקִישׁ", "תְּרֵיהוֹן", "מָרִין.", "אֲפִילוּ", "הָכָא", "אֶיפְשַׁר", "לָהֶן", "לְהוֹסִיף."]

abbrev mayReopen (canAdd yohananView : Bool) : Bool := canAdd || yohananView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 8).take 2 = ["רִבִּי", "אוֹשַׁעְיָה."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 26).take 2 = ["וְרֵישׁ", "לָקִישׁ"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 18).take 6 = ["בְּרַם", "הָכָא", "אֵי", "אֶיפְשַׁר", "לָהֶן", "לְהוֹסִיף."]) ∧
    (mayReopen false y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (c y : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 30).take 5 = ["אֲפִילוּ", "הָכָא", "אֶיפְשַׁר", "לָהֶן", "לְהוֹסִיף."]) ∧
    (mayReopen c true = true ∧ (mayReopen c y = false ↔ c = false ∧ y = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases y <;> decide

end Talmud.MoreProofAfterTheVerdict
