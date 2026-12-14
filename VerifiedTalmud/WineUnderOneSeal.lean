import VerifiedTalmud.Catalog
/-! 31a:8. The first input counts seals, the flags mark wine and Rabbi Elazar’s view. Everything else is guarded by one seal; wine needs a second. On Rabbi Yoḥanan’s view even wine is guarded by one seal. -/
namespace Talmud.WineUnderOneSeal
open Catalog

def words : List String := ["אמר", "רבי", "אלעזר", "הכל", "משתמר", "בחותם", "אחד", "חוץ", "מן", "היין", "שאין", "משתמר", "בחותם", "אחד", "ור'", "יוחנן", "אמר", "אפי'", "יין", "משתמר", "בחותם", "אחד", "ולא", "פליגי", "הא", "כר\"א", "הא", "כרבנן"]

abbrev guarded (seals : Nat) (isWine elazarView : Bool) : Bool := decide (seals ≥ (if isWine && elazarView then 2 else 1))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רבי", "אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 2 = ["ור'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 7 = ["חוץ", "מן", "היין", "שאין", "משתמר", "בחותם", "אחד"]) ∧
    (guarded 1 true true = false ∧ guarded 1 false true = true ∧ guarded 2 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 5 = ["אפי'", "יין", "משתמר", "בחותם", "אחד"]) ∧
    (guarded 1 true false = true ∧ guarded 0 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WineUnderOneSeal
