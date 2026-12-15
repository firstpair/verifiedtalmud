import VerifiedTalmud.Catalog
/-! 43a:7. The flags say “take out” and “outside the camp” are written. For Rav Ashi “take out” already means outside one camp and “outside the camp” adds another, so the two together give two. The function gives the one addressed by the objection: Rav Ashi. -/
namespace Talmud.RavAshiAndTheBurntBulls
open Catalog

def words : List String := ["אמרו", "ליה", "רבנן", "לרב", "אשי", "לדידך", "כל", "הני", "הוציא", "דכתיבי", "בפרים", "הנשרפים", "מאי", "דרשת", "בהו", "קשיא:"]

abbrev campsOutside (takeOut outsideCamp : Bool) : Nat := (if takeOut then 1 else 0) + (if outsideCamp then 1 else 0)
abbrev addressee (objection : Bool) : Option Person := if objection then some «rav-ashi» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 6).take 6 = ["כל", "הני", "הוציא", "דכתיבי", "בפרים", "הנשרפים"]) ∧
    (campsOutside true true = 2 ∧ campsOutside true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 6 = ["אמרו", "ליה", "רבנן", "לרב", "אשי", "לדידך"]) ∧
    (addressee true = some «rav-ashi» ∧ addressee false = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavAshiAndTheBurntBulls
