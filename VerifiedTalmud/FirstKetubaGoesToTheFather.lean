import VerifiedTalmud.Catalog
/-! 43b:3–4. The first flag marks a daughter widowed or divorced while only betrothed, the second Rabbi Yehuda’s view of the first ketuba. A betrothed daughter’s ketuba is the father’s; for one married off, Rabbi Yehuda gives the first ketuba to the father and the Sages give it to her. Following Rabbi Yehuda HaNasi, a presumption is set by two occurrences: a woman widowed twice is no longer fit to marry. -/
namespace Talmud.FirstKetubaGoesToTheFather
open Catalog

def paragraph3 : List String := ["מתני׳", "המארס", "את", "בתו", "וגרשה", "אירסה", "ונתארמלה", "כתובתה", "שלו", "השיאה", "וגרשה", "השיאה", "ונתארמלה", "כתובתה", "שלה", "ר'", "יהודה", "אומר", "הראשונה", "של", "אב", "אמרו", "לו", "(אם)", "משהשיאה", "אין", "לאביה", "רשות", "בה:"]
def paragraph4 : List String := ["גמ׳", "טעמא", "דהשיאה", "וגרשה", "השיאה", "ונתארמלה", "אבל", "נתארמלה", "תרי", "זמני", "תו", "לא", "חזיא", "לאינסובי", "ואגב", "אורחיה", "קא", "סתים", "לן", "תנא", "כרבי", "דאמר", "בתרי", "זמני", "הויא", "חזקה:"]

def words : List String := paragraph3 ++ paragraph4
abbrev fatherGets (stillBetrothed yehudaFirst : Bool) : Bool := stillBetrothed || yehudaFirst
abbrev fitToMarry (widowedTimes limit : Nat) : Bool := decide (widowedTimes < limit)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 3 = ["הראשונה", "של", "אב"]) ∧
    (fatherGets false y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (w : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 51).take 4 = ["בתרי", "זמני", "הויא", "חזקה:"]) ∧
    (w ≥ 2 → fitToMarry w 2 = false) := by
  refine ⟨by decide, ?_⟩
  intro h
  unfold fitToMarry
  simp
  omega

end Talmud.FirstKetubaGoesToTheFather
