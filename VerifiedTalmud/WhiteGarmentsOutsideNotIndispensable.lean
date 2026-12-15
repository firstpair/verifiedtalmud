import VerifiedTalmud.Catalog
/-! 40a:11–12. Rabbi Yehuda says rites performed in white garments outside the Holy of Holies do not prevent one another. The flags mark white garments and a rite inside. The baraita explicitly speaks of the inner applications. The flags mark an inner rite and reading it as outer. -/
namespace Talmud.WhiteGarmentsOutsideNotIndispensable
open Catalog

def paragraph11 : List String := ["לא", "דאקדים", "מתנות", "דפר", "במזבח", "מקמי", "מתנות", "דשעיר", "בהיכל", "ורבי", "יהודה", "היא", "דאמר", "דברים", "הנעשין", "בבגדי", "לבן", "בחוץ", "לא", "מעכבי"]
def paragraph12 : List String := ["והא", "במתנות", "שבפנים", "קתני"]

def words : List String := paragraph11 ++ paragraph12
abbrev indispensable (whiteGarments inside : Bool) : Bool := whiteGarments && inside
abbrev fitsBaraita (inner readingOutside : Bool) : Bool := inner && !readingOutside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 7 = ["דברים", "הנעשין", "בבגדי", "לבן", "בחוץ", "לא", "מעכבי"]) ∧
    (indispensable true false = false ∧ indispensable true true = true ∧ indispensable false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 4 = ["והא", "במתנות", "שבפנים", "קתני"]) ∧
    (fitsBaraita true true = false ∧ fitsBaraita true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhiteGarmentsOutsideNotIndispensable
