import VerifiedTalmud.Catalog
/-! 53a:9–10. A true flag marks her main marriage contract, which is not owed when she dies first. The clause must mean something else. Record the named speaker of the explanation. -/
namespace Talmud.HeirsOfKetubah
open Catalog

def paragraph9 : List String := ["מתיב", "רב", "אידי", "בר", "אבין", "מתה", "אין", "יורשין", "של", "זה", "ואין", "יורשין", "של", "זה", "יורשין", "כתובתה", "והוינן", "בה", "כתובתה", "מאי", "עבידתה"]
def paragraph10 : List String := ["ואמר", "רב", "פפא", "כתובת", "בנין", "דכרין", "ואמאי", "הכא", "נמי", "לימא", "יצר", "אנסה"]

def words : List String := paragraph9 ++ paragraph10
abbrev explainedBy (p : Person) : Bool := decide (p = «rav-pappa»)
abbrev meant (mainKetubah : Bool) := !mainKetubah

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 23).take 1 = ["פפא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 14).take 2 = ["יורשין", "כתובתה"] ∧
     (words.drop 18).take 3 = ["כתובתה", "מאי", "עבידתה"]) ∧
    (meant m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 21).take 6 = ["ואמר", "רב", "פפא", "כתובת", "בנין", "דכרין"]) ∧
    (explainedBy «rav-pappa» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeirsOfKetubah
