import VerifiedTalmud.Catalog
/-! 68a:13–14. What permits: 1 the omer offering, 2 dawn of the sixteenth. While the Temple stands, the omer; when it does not, dawn. Two verses: “until you bring” (the omer) and “until this very day” (the day itself); one applies in each period. The flag marks the Temple standing. -/
namespace Talmud.OmerOrDawnPermitsTheNewCrop
open Catalog

def paragraph13 : List String := ["גמ׳", "רב", "ושמואל", "דאמרי", "תרוייהו", "בזמן", "שבית", "המקדש", "קיים", "עומר", "מתיר", "בזמן", "שאין", "בית", "המקדש", "קיים", "האיר", "מזרח", "מתיר"]
def paragraph14 : List String := ["מאי", "טעמא", "תרי", "קראי", "כתיבי", "כתיב", "(ויקרא", "כג,", "יד)", "עד", "(יום)", "הביאכם", "וכתיב", "עד", "עצם", "היום", "הזה", "הא", "כיצד"]

def words : List String := paragraph13 ++ paragraph14
abbrev permits (templeStands : Bool) : Nat := if templeStands then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 2 = ["ושמואל", "דאמרי"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 14 = ["בזמן", "שבית", "המקדש", "קיים", "עומר", "מתיר", "בזמן", "שאין", "בית", "המקדש", "קיים", "האיר", "מזרח", "מתיר"]) ∧
    (permits true = 1 ∧ permits false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 21).take 3 = ["תרי", "קראי", "כתיבי"]) ∧
    (permits true ≠ permits false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OmerOrDawnPermitsTheNewCrop
