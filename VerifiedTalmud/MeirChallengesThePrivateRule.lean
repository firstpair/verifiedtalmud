import VerifiedTalmud.Catalog
/-! 50a:8. Rabbi Meir gives three private offerings. Each takes precedence over both Shabbat and ritual impurity in this argument. Even restricting the proposed exclusion to just one of the two impediments fails. The Passover offering alone contradicts each restriction. -/
namespace Talmud.MeirChallengesThePrivateRule
open Catalog

def words : List String := ["אלא", "לתנא", "קמא", "קא", "מהדר", "ליה", "דשמעיה", "דקאמר", "קרבן", "צבור", "דוחה", "את", "השבת", "ואת", "הטומאה", "וקרבן", "יחיד", "אינו", "דוחה", "לא", "את", "השבת", "ולא", "את", "הטומאה", "אמר", "לו", "רבי", "מאיר", "קרבן", "יחיד", "כללא", "הוא", "והלא", "פר", "יום", "הכפורים", "וחביתי", "כהן", "גדול", "ופסח", "דקרבן", "יחיד", "הוא", "ודוחין", "את", "השבת", "ואת", "הטומאה"]

inductive Offering where | bull | cakes | paschal deriving DecidableEq
def communal : Offering → Bool
  | .bull | .cakes | .paschal => false
def overrides : Offering → Bool × Bool
  | .bull | .cakes | .paschal => (true,true)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 27).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (o : Offering) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 33).take 16 = ["והלא", "פר", "יום", "הכפורים", "וחביתי", "כהן", "גדול", "ופסח", "דקרבן", "יחיד", "הוא", "ודוחין", "את", "השבת", "ואת", "הטומאה"]) ∧
    (communal o = false ∧ overrides o = (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 10 = ["וקרבן", "יחיד", "אינו", "דוחה", "לא", "את", "השבת", "ולא", "את", "הטומאה"] ∧
     (words.drop 29).take 4 = ["קרבן", "יחיד", "כללא", "הוא"]) ∧
    ((¬ ∀ o, communal o = false → (overrides o).1 = false) ∧ (¬ ∀ o, communal o = false → (overrides o).2 = false)) := by
  refine ⟨by decide, ?_⟩
  constructor <;> intro h <;> have bad := h .paschal rfl <;> contradiction

end Talmud.MeirChallengesThePrivateRule
