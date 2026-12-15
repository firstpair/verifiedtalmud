import VerifiedTalmud.Catalog
/-! 168b:3–4. The first flag says the document was torn deliberately, the second that its writing remains legible. A deliberate tear invalidates it; an accidental tear or a smudge leaves it valid as long as the imprint is recognizable. Rav Yehuda (bar Yeḥezkel): “torn” means the tear the court makes to cancel a document, “became torn” any other tear. Only the court’s tear defeats a legible document. -/
namespace Talmud.TornByTheCourtOrByAccident
open Catalog

def paragraph3 : List String := ["נקרע", "פסול", "נתקרע", "כשר", "נמחק", "או", "נטשטש", "אם", "רישומו", "ניכר", "כשר"]
def paragraph4 : List String := ["ה\"ד", "נקרע", "ה\"ד", "נתקרע", "אמר", "רב", "יהודה", "נקרע", "קרע", "של", "בית", "דין", "נתקרע", "קרע", "שאינו", "של", "ב\"ד"]

def words : List String := paragraph3 ++ paragraph4
abbrev documentValid (tornByCourt legible : Bool) : Bool := !tornByCourt && legible

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 15).take 4 = ["אמר", "רב", "יהודה", "נקרע"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 4 = ["נקרע", "פסול", "נתקרע", "כשר"]) ∧
    (documentValid true l = false ∧ documentValid false true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 18).take 5 = ["נקרע", "קרע", "של", "בית", "דין"]) ∧
    (documentValid c true = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TornByTheCourtOrByAccident
