import VerifiedTalmud.Catalog
/-! 29b:4–6. The first flag marks a tanned hide, the second the hide of a female. Tanned hides are permitted, since he would not trouble to tan a firstborn’s hide; Rabbi Eliezer also permits a female’s hide, which cannot be a firstborn. He is Rabbi Eliezer ben Hyrcanus. The first flag marks deer meat, the second a suspect seller. Deer meat can be confused with calf, so even it is not bought from a suspect. -/
namespace Talmud.BuyingFromOneSuspectOfFirstborns
open Catalog

def paragraph4 : List String := ["מתני׳", "החשוד", "על", "הבכורות", "אין", "לוקחין", "ממנו", "בשר", "צבאים", "ולא", "עורות", "שאינן", "עבודים", "רבי", "אליעזר", "אומר", "לוקחין", "ממנו", "עורות", "של", "נקבה", "ואין", "לוקחין", "ממנו", "צמר", "מלובן", "וצואי", "אבל", "לוקחין", "ממנו", "טוי", "ובגדים:"]
def paragraph5 : List String := ["גמ׳", "בשר", "צבאים", "דמיחלף", "בדעגלה"]
def paragraph6 : List String := ["ולא", "עורות", "שאינן", "עבודים", "הא", "עבודים", "זבנינן", "אם", "איתא", "דבכור", "הוה", "לא", "הוה", "טרח", "ביה", "סבר", "אי", "שמעו", "ביה", "רבנן", "מפסדו", "לי", "מינאי:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev mayBuyHide (tanned female : Bool) : Bool := tanned || female
abbrev mayBuyMeat (deer : Bool) (suspect : Bool) : Bool := !suspect

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 13).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 5 = ["לוקחין", "ממנו", "עורות", "של", "נקבה"]) ∧
    (mayBuyHide t true = true ∧ mayBuyHide false false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 33).take 4 = ["בשר", "צבאים", "דמיחלף", "בדעגלה"]) ∧
    (mayBuyMeat d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BuyingFromOneSuspectOfFirstborns
