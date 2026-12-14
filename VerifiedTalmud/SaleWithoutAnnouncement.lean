import VerifiedTalmud.Catalog
/-! 52b:4. The flags record sale for the poll tax, for sustenance and for burial. The land was sold for the poll tax. -/
namespace Talmud.SaleWithoutAnnouncement
open Catalog

def words : List String := ["אמר", "רב", "אשי", "אנא", "ורב", "כהנא", "חתמינן", "אשטרא", "דאימיה", "דזעירא", "יתמא", "דמזבנא", "ארעא", "לכרגא", "בלא", "אכרזתא", "דאמרי", "נהרדעי", "לכרגא", "ולמזוני", "ולקבורה", "מזבנינן", "בלא", "אכרזתא:"]

abbrev noAnnouncement (tax food burial : Bool) := tax || food || burial

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 1 = ["אשי"]) else
  false

theorem textualCase (t f b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 18).take 6 = ["לכרגא", "ולמזוני", "ולקבורה", "מזבנינן", "בלא", "אכרזתא:"]) ∧
    (noAnnouncement t f b = true ↔ t = true ∨ f = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> cases b <;> decide

theorem consequence (f b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 11).take 5 = ["דמזבנא", "ארעא", "לכרגא", "בלא", "אכרזתא"]) ∧
    (noAnnouncement true f b = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases b <;> decide

end Talmud.SaleWithoutAnnouncement
