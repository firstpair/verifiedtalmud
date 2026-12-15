import VerifiedTalmud.Catalog
/-! 27a:8–9. Rava names two: “donkey” in the passage of the pit, by the view of Rabbi Yehuda (the Tanna Rabbi Yehuda bar Ilai), and “sheep” in the passage of the lost item, by everyone’s view. The first flag marks that the owner still wants the item, the second that it can be identified. Dung is renounced by its owner, so it need not be returned however it is identified. -/
namespace Talmud.DonkeyOfThePitAndSheepOfTheLostItem
open Catalog

def paragraph8 : List String := ["אלא", "אמר", "רבא", "חמור", "דבור", "לרבי", "יהודה", "ושה", "דאבידה", "לדברי", "הכל", "קשיא"]
def paragraph9 : List String := ["ואימא", "לגללים", "הוא", "דאתא", "גללים", "אפקורי", "מפקר", "להו", "ודילמא", "לסימנין", "הוא", "דאתא", "דאיבעיא", "לן", "סימנין", "דאורייתא", "או", "דרבנן", "כתב", "רחמנא", "שה", "דאפילו", "בסימנין", "מהדרינן", "וסימנין", "דאורייתא"]

def words : List String := paragraph8 ++ paragraph9
abbrev difficultTerms (donkeyPit sheepLost : Bool) : Nat := (if donkeyPit then 1 else 0) + (if sheepLost then 1 else 0)
abbrev mustReturn (ownerWants identifiable : Bool) : Bool := ownerWants && identifiable

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 5 = ["ושה", "דאבידה", "לדברי", "הכל", "קשיא"]) ∧
    (n = difficultTerms true true → n = 2) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

theorem consequence (i : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 4 = ["גללים", "אפקורי", "מפקר", "להו"]) ∧
    (mustReturn false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.DonkeyOfThePitAndSheepOfTheLostItem
