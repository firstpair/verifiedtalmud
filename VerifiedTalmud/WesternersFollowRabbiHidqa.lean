import VerifiedTalmud.Catalog
/-! 90b:1–2. The flags mark castration and that Rabbi Ḥideka’s view is held. Only on his view are descendants of Noah commanded against castration. The flags mark that a Jew arranged the castration and that the gentile is himself commanded. Placing a stumbling block applies only when the gentile is forbidden. -/
namespace Talmud.WesternersFollowRabbiHidqa
open Catalog

def paragraph1 : List String := ["דגנבין", "ארמאי", "ומגנחין", "יתהון", "מהו", "שלח", "להו", "הערמה", "אתעביד", "בהו", "אערימו", "עלייהו", "ויזדבנון"]
def paragraph2 : List String := ["אמר", "רב", "פפא", "בני", "מערבא", "סברי", "לה", "כר'", "חידקא", "דאמר", "בני", "נח", "מצווין", "על", "הסירוס", "וקא", "עברי", "משום", "(ויקרא", "יט,", "יד)", "ולפני", "עור", "לא", "תתן", "מכשול"]

def words : List String := paragraph1 ++ paragraph2
abbrev noahideForbidden (castration hidqaView : Bool) : Bool := castration && hidqaView
abbrev jewTransgresses (arranged gentileCommanded : Bool) : Bool := arranged && gentileCommanded

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 14).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-hidqa» then decide ((words.drop 21).take 1 = ["חידקא"]) else
  false

theorem textualCase (c h : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-hidqa» = true ∧
     (words.drop 23).take 5 = ["בני", "נח", "מצווין", "על", "הסירוס"]) ∧
    (noahideForbidden c h = true → h = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

theorem consequence (a g : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-hidqa» = true ∧
     (words.drop 34).take 5 = ["ולפני", "עור", "לא", "תתן", "מכשול"]) ∧
    (jewTransgresses a g = true ↔ a = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases g <;> decide

end Talmud.WesternersFollowRabbiHidqa
