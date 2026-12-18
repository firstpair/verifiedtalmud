import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 11a:17. The exposition uses the singular beginning and ending formulas three times to express persistence in wrongdoing. Dathan and Aviram share the sole plural formula. Counting persons in the singular and paired clauses recovers five. -/
namespace Talmud.FourExamplesOfContinuityInMegillah
open Catalog

def words : List String := ["הוא", "אחשורוש", "הוא", "ברשעו", "מתחילתו", "ועד", "סופו", "(בראשית", "לו,", "מג)", "הוא", "עשו", "הוא", "ברשעו", "מתחילתו", "ועד", "סופו", "(במדבר", "כו,", "ט)", "הוא", "דתן", "ואבירם", "הן", "ברשען", "מתחילתן", "ועד", "סופן", "(דברי", "הימים", "ב", "כח,", "כב)", "הוא", "המלך", "אחז", "הוא", "ברשעו", "מתחילתו", "ועד", "סופו"]

abbrev count155 (w : String) := (words.filter (· == w)).length

def inPassage (p : Person) : Bool :=
  if p = «ahasuerus» then decide ((words.drop 1).take 1 = ["אחשורוש"]) else
  if p = «esau» then decide ((words.drop 11).take 1 = ["עשו"]) else
  if p = «dathan» then decide ((words.drop 21).take 1 = ["דתן"]) else
  if p = «aviram1» then decide ((words.drop 22).take 1 = ["ואבירם"]) else
  if p = «ahaz» then decide ((words.drop 35).take 1 = ["אחז"]) else
  false


def participant (p : Person) : Bool :=
  if p = «datan-and-aviram» then decide ((words.drop 21).take 2 = ["דתן", "ואבירם"]) else
  false

theorem textualCase  :
    (participant «datan-and-aviram» = true) ∧
    ((inPassage «ahasuerus» = true ∧
     inPassage «esau» = true ∧
     inPassage «dathan» = true ∧
     inPassage «aviram1» = true ∧
     inPassage «ahaz» = true ∧
     (words.drop 0).take 7 = ["הוא", "אחשורוש", "הוא", "ברשעו", "מתחילתו", "ועד", "סופו"] ∧
     (words.drop 10).take 7 = ["הוא", "עשו", "הוא", "ברשעו", "מתחילתו", "ועד", "סופו"] ∧
     (words.drop 33).take 8 = ["הוא", "המלך", "אחז", "הוא", "ברשעו", "מתחילתו", "ועד", "סופו"]) ∧
    (count155 "ברשעו" = 3 ∧ count155 "מתחילתו" = 3 ∧ count155 "סופו" = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «datan-and-aviram» = true) ∧
    ((inPassage «ahasuerus» = true ∧
     inPassage «esau» = true ∧
     inPassage «dathan» = true ∧
     inPassage «aviram1» = true ∧
     inPassage «ahaz» = true ∧
     (words.drop 20).take 8 = ["הוא", "דתן", "ואבירם", "הן", "ברשען", "מתחילתן", "ועד", "סופן"]) ∧
    (count155 "ברשען" = 1 ∧ count155 "ברשעו" + count155 "ברשען" = 4 ∧ count155 "ברשעו" + 2 * count155 "ברשען" = 5)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourExamplesOfContinuityInMegillah
