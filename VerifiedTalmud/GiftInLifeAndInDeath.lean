import VerifiedTalmud.Catalog
/-! 153a:3–4. The deed says both in life and in death. A true second flag selects Rav’s view. The words in life are only a good omen, so the mention of death decides. -/
namespace Talmud.GiftInLifeAndInDeath
open Catalog

def paragraph3 : List String := ["ההיא", "מתנתא", "דהוה", "כתוב", "בה", "בחיים", "ובמות", "רב", "אמר", "הרי", "היא", "כמתנת", "שכיב", "מרע", "ושמואל", "אמר", "הרי", "היא", "כמתנת", "בריא"]
def paragraph4 : List String := ["רב", "אמר", "הרי", "היא", "כמתנת", "שכיב", "מרע", "מדכתיב", "בה", "במות", "אחר", "מיתה", "קאמר", "ליה", "והאי", "דכתיב", "בחיים", "סימן", "בעלמא", "דחיי"]

def words : List String := paragraph3 ++ paragraph4
abbrev asDeathbedGift (saysInDeath likeRav : Bool) := saysInDeath && likeRav

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 7).take 4 = ["רב", "אמר", "הרי", "היא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 14).take 4 = ["ושמואל", "אמר", "הרי", "היא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 13 = ["רב", "אמר", "הרי", "היא", "כמתנת", "שכיב", "מרע", "ושמואל", "אמר", "הרי", "היא", "כמתנת", "בריא"]) ∧
    (asDeathbedGift true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 34).take 6 = ["והאי", "דכתיב", "בחיים", "סימן", "בעלמא", "דחיי"]) ∧
    (asDeathbedGift d true = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.GiftInLifeAndInDeath
