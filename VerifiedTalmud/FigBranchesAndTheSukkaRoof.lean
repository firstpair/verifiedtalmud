import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 13b:9. The flags mark that the waste exceeds the food, that the straw exceeds handles and food together, and that the ruling follows Aḥerim. On the first view only the waste-over-food test counts. The Gemara asks whether Rav Menashya bar Gadda’s statement depends on this dispute. On the view of Aḥerim the straw must exceed the handles and the food together; the first test does not decide. -/
namespace Talmud.FigBranchesAndTheSukkaRoof
open Catalog

def words : List String := ["נימא", "דרב", "מנשיא", "בר", "גדא", "תנאי", "היא", "דתניא", "סוכי", "תאנים", "ובהן", "תאנים", "פרכילין", "ובהן", "ענבים", "קשין", "ובהן", "שבלים", "מכבדות", "ובהן", "תמרים", "כולן", "אם", "פסולת", "מרובה", "על", "האוכלין", "כשרה", "ואם", "לאו", "פסולה", "אחרים", "אומרים", "עד", "שיהו", "קשין", "מרובין", "על", "הידות", "ועל", "האוכלין"]

abbrev fitRoof (wasteMajority stalksMajority othersView : Bool) : Bool := if othersView then stalksMajority else wasteMajority

def inPassage (p : Person) : Bool :=
  if p = «rav-menashya-b-gada» then decide ((words.drop 1).take 4 = ["דרב", "מנשיא", "בר", "גדא"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «rav-menashya-b-gada» = true ∧
     (words.drop 21).take 7 = ["כולן", "אם", "פסולת", "מרובה", "על", "האוכלין", "כשרה"]) ∧
    (fitRoof w s false = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (w s : Bool) :
    (inPassage «rav-menashya-b-gada» = true ∧
     (words.drop 33).take 6 = ["עד", "שיהו", "קשין", "מרובין", "על", "הידות"]) ∧
    (fitRoof w s true = s) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.FigBranchesAndTheSukkaRoof
