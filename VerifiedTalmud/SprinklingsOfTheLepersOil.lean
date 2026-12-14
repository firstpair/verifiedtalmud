import VerifiedTalmud.Catalog
/-! 44a:19. The first flag marks that its sprinklings permit it, the second an improper intent during them. On Rebbi’s view the sprinklings permit the oil. What permits an item also renders it piggul when done with improper intent; both are needed. -/
namespace Talmud.SprinklingsOfTheLepersOil
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "הא", "מני", "רבי", "היא", "דאמר", "לוג", "שמן", "של", "מצורע", "מתנותיו", "שרו", "ליה.", "ומדמתנותיו", "שרו", "ליה", "--", "מתנותיו", "מפגלי", "ליה,"]

abbrev piggulApplies (permits wrongIntent : Bool) : Bool := permits && wrongIntent

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יוסף", "הא"]) else
  if p = «rabi» then decide ((words.drop 4).take 3 = ["מני", "רבי", "היא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 8).take 6 = ["לוג", "שמן", "של", "מצורע", "מתנותיו", "שרו"]) ∧
    (piggulApplies true i = i ∧ piggulApplies false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (p i : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 19).take 2 = ["מתנותיו", "מפגלי"]) ∧
    (piggulApplies p i = true ↔ p = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

end Talmud.SprinklingsOfTheLepersOil
