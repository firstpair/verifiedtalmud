import VerifiedTalmud.Catalog
/-! 16b:10–12. Rites: 0 removing the handful, 1 conveying it, 2 burning it. The flag says conveying is like removing (Rabbi Yoḥanan) rather than like burning (Reish Lakish). Intent of piggul during removal makes piggul on all views; during conveying only if conveying is like removal; burning the handful alone is part of the permitting factors and disputed. Rabbi Yoḥanan holds that a rite which does not itself permit the offering is significant enough to render it piggul on its own. The flags are Rabbi Yoḥanan’s view and whether the rite permits the offering. -/
namespace Talmud.ConveyingLikeRemovingTheHandful
open Catalog

def paragraph10 : List String := ["אמר", "ר'", "יוחנן", "הולכה", "כקמיצה", "וריש", "לקיש", "אמר", "הולכה", "כהקטרה"]
def paragraph11 : List String := ["בשלמא", "לריש", "לקיש", "איכא", "נמי", "הולכה", "דלבונה", "אלא", "לרבי", "יוחנן", "מ\"ט"]
def paragraph12 : List String := ["אמר", "רבא", "קסבר", "רבי", "יוחנן", "כל", "עבודה", "שאינה", "מתרת", "עבודה", "חשובה", "היא", "לפגל", "עליה", "בפני", "עצמה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev piggulByAll (conveyingLikeRemoval : Bool) (rite : Nat) : Bool := rite = 0 || (rite = 1 && conveyingLikeRemoval)
abbrev significantAlone (yochanan permitsOffering : Bool) : Bool := yochanan && !permitsOffering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 4 = ["אמר", "ר'", "יוחנן", "הולכה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 3 = ["וריש", "לקיש", "אמר"]) else
  if p = «rava» then decide ((words.drop 21).take 3 = ["אמר", "רבא", "קסבר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 7 = ["הולכה", "כקמיצה", "וריש", "לקיש", "אמר", "הולכה", "כהקטרה"]) ∧
    (piggulByAll c 0 = true ∧ piggulByAll true 1 = true ∧ piggulByAll false 1 = false ∧ piggulByAll c 2 = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 11 = ["כל", "עבודה", "שאינה", "מתרת", "עבודה", "חשובה", "היא", "לפגל", "עליה", "בפני", "עצמה"]) ∧
    (significantAlone true false = true ∧ significantAlone true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConveyingLikeRemovingTheHandful
