import VerifiedTalmud.Catalog
/-! 102a:1. The answer invokes Giddel on the particular class of marriage stipulations. Assume the parental agreements of Ketubot 102a:2. Model this route to a binding undertaking alone. -/
namespace Talmud.GiddelsDocumentsOfStipulation
open Catalog

def words : List String := ["לא", "בשטרי", "פסיקתא", "וכדרב", "גידל"]

abbrev reporter := «rav-giddel»
abbrev binds (agreed betrothed : Bool) := agreed && betrothed

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 3).take 2 = ["וכדרב", "גידל"]) else
  false

theorem textualCase  :
    (inPassage «rav-giddel» = true ∧
     (words.drop 0).take 5 = ["לא", "בשטרי", "פסיקתא", "וכדרב", "גידל"]) ∧
    (reporter = «rav-giddel» ∧ words.take 2 = ["לא","בשטרי"] ∧ words[2]? = some "פסיקתא") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav-giddel» = true ∧
     (words.drop 1).take 4 = ["בשטרי", "פסיקתא", "וכדרב", "גידל"]) ∧
    (binds a true ≠ binds a false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.GiddelsDocumentsOfStipulation
