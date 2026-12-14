import VerifiedTalmud.Catalog
/-! 27a:5–6. Ox, donkey, sheep and garment, one each. The flags mark signs on the animal and signs on its saddle. A garment teaches return by signs of the item itself; the donkey adds return even by the saddle’s signs. -/
namespace Talmud.FourItemsInTheLostPropertyVerse
open Catalog

def paragraph5 : List String := ["אמר", "רבא", "למה", "לי", "דכתב", "רחמנא", "שור", "חמור", "שה", "ושמלה"]
def paragraph6 : List String := ["צריכי", "דאי", "כתב", "רחמנא", "שמלה", "הוה", "אמינא", "ה\"מ", "בעדים", "דגופה", "וסימנין", "דגופה", "אבל", "חמור", "בעדים", "דאוכף", "וסימנין", "דאוכף", "אימא", "לא", "מהדרינן", "ליה", "כתב", "רחמנא", "חמור", "דאפילו", "חמור", "בסימני", "האוכף"]

def words : List String := paragraph5 ++ paragraph6
abbrev returned (bodySigns saddleSigns : Bool) := bodySigns || saddleSigns

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "למה"]) else
  false

theorem textualCase (ox donkey sheep garment : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 8 = ["למה", "לי", "דכתב", "רחמנא", "שור", "חמור", "שה", "ושמלה"]) ∧
    (ox = 1 → donkey = 1 → sheep = 1 → garment = 1 → ox + donkey + sheep + garment = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 32).take 7 = ["כתב", "רחמנא", "חמור", "דאפילו", "חמור", "בסימני", "האוכף"]) ∧
    (returned b true = true ∧ returned false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FourItemsInTheLostPropertyVerse
