import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3:7:2. The first flag marks the rule that repulsive objects are set aside, the second a used lamp. Under that rule a new lamp may be moved, a used one not. The flags are as above. The baraita on the basket turned over for the chicks follows the view without that rule, which they assign to Rebbi Joḥanan; without it even a used lamp may be moved. Rebbi Ḥiyya bar Ada (חייא) is taken to be rebbi-hiyya-b-ada. -/
namespace Talmud.UsedLampAndTheChicksBasket
open Catalog

def words : List String := ["הלכה:", "מְטַלְטְלִין", "נֵר", "חָדָשׁ", "אֲבָל", "לֹא", "יָשָׁן", "כול׳.", "הָתִיב", "רִבִּי", "חִיָיא", "בַּר", "אָדָא.", "וְהָא", "תַנִּינָן.", "כּוֹפִין", "סַל", "לִפְנֵי", "הָאֶפְרוֹחִין", "שֶׁיַּעֲלוּ", "וְשֶׁיֵּרְדוּ.", "אָמְרִין.", "הָדָא", "דְרִבִּי", "יוֹחָנַן."]

abbrev mayMove (repulsionRule usedLamp : Bool) := !(repulsionRule && usedLamp)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hiyya-b-ada» then decide ((words.drop 8).take 5 = ["הָתִיב", "רִבִּי", "חִיָיא", "בַּר", "אָדָא."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 3 = ["הָדָא", "דְרִבִּי", "יוֹחָנַן."]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rebbi-hiyya-b-ada» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 6 = ["מְטַלְטְלִין", "נֵר", "חָדָשׁ", "אֲבָל", "לֹא", "יָשָׁן"]) ∧
    (mayMove r false = true ∧ mayMove true true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (u : Bool) :
    (inPassage «rebbi-hiyya-b-ada» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 4 = ["כּוֹפִין", "סַל", "לִפְנֵי", "הָאֶפְרוֹחִין"]) ∧
    (mayMove false u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.UsedLampAndTheChicksBasket
