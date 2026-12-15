import VerifiedTalmud.Catalog
/-! 141b:10–11. He was heard only about a gift to an entity that exists in the world; nothing shows he says it of one not yet in the world. The flag marks that the recipient exists. It proposes Rabbi Yoḥanan ben Beroka, who compares a gift to inheritance, holding like Rabbi Yosei; anyone the model marks as that source is he. -/
namespace Talmud.YohananBenBerokaOnGiftToTheUnborn
open Catalog

def paragraph10 : List String := ["אימור", "דשמעת", "ליה", "לרבי", "יוחנן", "בן", "ברוקה", "לדבר", "שישנו", "בעולם", "לדבר", "שאינו", "בעולם", "מי", "אמר"]
def paragraph11 : List String := ["ולימא", "ליה", "רבי", "יוחנן", "בן", "ברוקה", "היא", "וסבר", "לה", "כרבי", "יוסי", "מי", "יימר", "דסבר", "לה"]

def words : List String := paragraph10 ++ paragraph11
abbrev heldGift (existsInWorld : Bool) : Bool := existsInWorld
abbrev holds (p : Person) : Bool := decide (p = «rabbi-yohanan-b-berokah»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 17).take 4 = ["רבי", "יוחנן", "בן", "ברוקה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 7).take 8 = ["לדבר", "שישנו", "בעולם", "לדבר", "שאינו", "בעולם", "מי", "אמר"]) ∧
    (heldGift true = true ∧ heldGift e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 15).take 7 = ["ולימא", "ליה", "רבי", "יוחנן", "בן", "ברוקה", "היא"]) ∧
    (∀ p : Person, holds p = true → p = «rabbi-yohanan-b-berokah») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.YohananBenBerokaOnGiftToTheUnborn
