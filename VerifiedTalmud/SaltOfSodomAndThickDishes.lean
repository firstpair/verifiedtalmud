import VerifiedTalmud.Catalog
/-! 39a:2–3. The mishna speaks of coarse salt of Sodom, which is not nullified; the baraita of fine salt, which is. Water is always nullified. The mishna speaks of a thick dish, where the water is nullified; the second baraita of a thin one. In dough it is always nullified. -/
namespace Talmud.SaltOfSodomAndThickDishes
open Catalog

def paragraph2 : List String := ["רבי", "יהודה", "פוטר", "במים:", "מים", "אין", "מלח", "לא", "והא", "תניא", "ר'", "יהודה", "אומר", "מים", "ומלח", "בטלין", "בין", "בעיסה", "בין", "בקדרה", "לא", "קשיא", "הא", "במלח", "סדומית", "הא", "במלח", "אסתרוקנית"]
def paragraph3 : List String := ["והתניא", "ר'", "יהודה", "אומר", "מים", "ומלח", "בטלין", "בעיסה", "ואין", "בטלין", "בקדרה", "מפני", "רוטבה", "לא", "קשיא", "הא", "בעבה", "הא", "ברכה:"]

def words : List String := paragraph2 ++ paragraph3
abbrev nullified (isSalt coarse : Bool) : Bool := !(isSalt && coarse)
abbrev nullifiedIn (inPot thick : Bool) : Bool := !inPot || thick

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 4 = ["יהודה", "אומר", "מים", "ומלח"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 6 = ["הא", "במלח", "סדומית", "הא", "במלח", "אסתרוקנית"]) ∧
    (nullified true c = !c ∧ nullified false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 41).take 6 = ["לא", "קשיא", "הא", "בעבה", "הא", "ברכה:"]) ∧
    (nullifiedIn false t = true ∧ nullifiedIn true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SaltOfSodomAndThickDishes
