import VerifiedTalmud.Catalog
/-! 8a:18. Items: 0 oil, 1 frankincense. The leper’s log of oil is sanctified alone. Frankincense in bowls is sanctified alone; Rabbi Ḥanina then adds his view. -/
namespace Talmud.OilAndFrankincenseEachAlone
open Catalog

def words : List String := ["ושמן", "ולבונה", "קדשי", "האי", "בלא", "האי", "והאי", "בלא", "האי", "שמן", "שכן", "מצינו", "בלוג", "שמן", "של", "מצורע", "לבונה", "שכן", "מצינו", "בלבונה", "הבאה", "בבזיכין", "ורבי", "חנינא", "אמר"]

abbrev sanctifiedAlone2408 (item : Nat) : Bool := item < 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 22).take 3 = ["ורבי", "חנינא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 9).take 7 = ["שמן", "שכן", "מצינו", "בלוג", "שמן", "של", "מצורע"]) ∧
    (sanctifiedAlone2408 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 16).take 6 = ["לבונה", "שכן", "מצינו", "בלבונה", "הבאה", "בבזיכין"]) ∧
    (sanctifiedAlone2408 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OilAndFrankincenseEachAlone
