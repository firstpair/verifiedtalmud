import VerifiedTalmud.Catalog
/-! 74b:4–5. The flags mark sunset, needing an atonement offering, and having brought it. The verse speaks of these two, who like one impure by a corpse bring no atonement offering, so sunset alone permits teruma. The flags are as before. The Gemara suggests that such a person may not eat until he brings his offering. -/
namespace Talmud.SunsetWithoutAtonement
open Catalog

def paragraph4 : List String := ["לא", "ס\"ד", "דתנא", "דבי", "ר'", "ישמעאל", "בזב", "בעל", "שתי", "ראיות", "ובמצורע", "מוסגר", "הכתוב", "מדבר", "דומיא", "דטמא", "נפש", "מה", "טמא", "נפש", "דלאו", "בר", "כפרה", "הוא", "הני", "נמי", "דלאו", "בני", "כפרה", "נינהו"]
def paragraph5 : List String := ["ואימא", "הני", "מילי", "דלאו", "בר", "כפרה", "אבל", "דבר", "כפרה", "עד", "דמייתי", "כפרה"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayEatTeruma (sunset needsAtonement brought : Bool) := sunset && (!needsAtonement || brought)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 3).take 3 = ["דבי", "ר'", "ישמעאל"]) else
  false

theorem textualCase (n b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 14).take 3 = ["דומיא", "דטמא", "נפש"]) ∧
    (mayEatTeruma true false b = true ∧ mayEatTeruma false n b = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases b <;> decide

theorem consequence (s t : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 30).take 6 = ["ואימא", "הני", "מילי", "דלאו", "בר", "כפרה"]) ∧
    (mayEatTeruma true true false = false ∧ mayEatTeruma true true true = true ∧ mayEatTeruma s false t = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.SunsetWithoutAtonement
