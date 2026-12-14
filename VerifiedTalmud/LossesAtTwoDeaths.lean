import VerifiedTalmud.Catalog
/-! 49b:17. Code the crowns of wisdom as one and the men of deeds as two. Zero means that no loss is recorded here for that person. The record follows the wording of this paragraph. Abba Yose ben Katonta, named next, is not modeled. -/
namespace Talmud.LossesAtTwoDeaths
open Catalog

def words : List String := ["משמת", "רבי", "אלעזר", "בן", "עזריה", "בטלו", "עטרות", "חכמה", "(משלי", "יד,", "כד)", "שעטרת", "חכמים", "עשרם", "משמת", "רבי", "חנינא", "בן", "דוסא", "בטלו", "אנשי", "מעשה", "משמת", "אבא", "יוסי", "בן", "קטונתא", "בטלו", "חסידים", "ולמה", "נקרא", "שמו", "אבא", "יוסי", "בן", "קטונתא", "שהיה", "מקטני", "חסידים"]

abbrev ended (p : Person) : Nat := if p = «rabbi-elazar-b-azaryah» then 1 else if p = «rabbi-chanina-b-dosa» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 2).take 3 = ["אלעזר", "בן", "עזריה"]) else
  if p = «rabbi-chanina-b-dosa» then decide ((words.drop 16).take 3 = ["חנינא", "בן", "דוסא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-chanina-b-dosa» = true ∧
     (words.drop 0).take 8 = ["משמת", "רבי", "אלעזר", "בן", "עזריה", "בטלו", "עטרות", "חכמה"]) ∧
    (ended «rabbi-elazar-b-azaryah» = 1 ∧ ended «rabbi-chanina-b-dosa» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-chanina-b-dosa» = true ∧
     (words.drop 14).take 8 = ["משמת", "רבי", "חנינא", "בן", "דוסא", "בטלו", "אנשי", "מעשה"]) ∧
    (ended «rabbi-elazar-b-azaryah» ≠ ended «rabbi-chanina-b-dosa») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LossesAtTwoDeaths
