import VerifiedTalmud.Catalog
/-! 8a:2. Rava: if the garment was woven with gold they divide it. Each half is still fit for princes; flags: the halves remain fit for princes. -/
namespace Talmud.GoldThreadGarmentForPrinces
open Catalog

def words : List String := ["והא", "דאמר", "רבא", "אם", "היתה", "טלית", "מוזהבת", "חולקין", "ה\"נ", "דפלגי", "לה", "הא", "אפסדוה", "הא", "לא", "קשיא", "דחזיא", "לבני", "מלכים"]

abbrev divisible (gold forPrinces : Bool) : Bool := !gold || forPrinces

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 3).take 5 = ["אם", "היתה", "טלית", "מוזהבת", "חולקין"]) ∧
    (divisible true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 3 = ["דחזיא", "לבני", "מלכים"]) ∧
    (divisible true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.GoldThreadGarmentForPrinces
