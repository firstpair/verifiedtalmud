import VerifiedTalmud.Catalog
import VerifiedTalmud.JudahAndReubenAdmitted
/-! 7b:6. The reference is to the book of Job. The next paragraph names Judah and Reuben in that order and repeats the same ten words after each name, from admission through the reported reward. Use the continuation’s model, where shame means holding back. The judge offers precedents for candor. No inference about the present person’s guilt is drawn. -/
namespace Talmud.TheExampleOfOpenAdmission
open Catalog

def words : List String := ["ואומר", "לפניה", "וכו'", "ת\"ר", "אומר", "לפניה", "דברים", "של", "הגדה", "ומעשים", "שאירעו", "בכתובים", "הראשונים", "כגון", "(איוב", "טו,", "יח)", "אשר", "חכמים", "יגידו", "ולא", "כחדו", "מאבותם"]

abbrev examples1500 := Talmud.JudahAndReubenAdmitted.paragraph7
abbrev admitted1500 := Talmud.JudahAndReubenAdmitted.inheritsWorldToCome

def inPassage (p : Person) : Bool :=
  if p = «book-of-job» then decide ((words.drop 14).take 1 = ["(איוב"]) else
  false

theorem textualCase  :
    (inPassage «book-of-job» = true ∧
     (words.drop 6).take 7 = ["דברים", "של", "הגדה", "ומעשים", "שאירעו", "בכתובים", "הראשונים"] ∧
     (words.drop 17).take 6 = ["אשר", "חכמים", "יגידו", "ולא", "כחדו", "מאבותם"]) ∧
    (examples1500.take 1 = ["יהודה"] ∧ (examples1500.drop 11).take 1 = ["ראובן"] ∧ (examples1500.drop 1).take 10 = (examples1500.drop 12).take 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «book-of-job» = true ∧
     (words.drop 17).take 6 = ["אשר", "חכמים", "יגידו", "ולא", "כחדו", "מאבותם"]) ∧
    (admitted1500 a false ≠ admitted1500 a true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheExampleOfOpenAdmission
