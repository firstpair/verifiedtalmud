import VerifiedTalmud.Catalog
/-! 48b:9–10. Rabbi Akiva (ר״ע) reads “for his father and his mother” as forbidding impurity for them but allowing it for a met mitzva. The first flag marks a relative, the second a met mitzva. Even a High Priest who is also a nazirite does not become impure for his brother, but does for a met mitzva. The flag marks a met mitzva; the brother is a relative. -/
namespace Talmud.NaziriteAndTheMetMitzva
open Catalog

def paragraph9 : List String := ["ר\"ע", "אומר", "נפשות", "אלו", "הרחוקין", "מת", "אלו", "הקרובין", "לאביו", "ולאמו", "אינו", "מיטמא", "אבל", "מיטמא", "הוא", "למת", "מצוה"]
def paragraph10 : List String := ["לאחיו", "שאם", "היה", "כ\"ג", "והוא", "נזיר", "לאחיו", "אינו", "מיטמא", "אבל", "מיטמא", "הוא", "למת", "מצוה", "לאחותו", "כדתניא", "הרי", "שהיה", "הולך", "לשחוט", "את", "פסחו", "ולמול", "את", "בנו", "כו'"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayDefile (forRelative metMitzva : Bool) : Bool := metMitzva && !forRelative

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 9 = ["לאביו", "ולאמו", "אינו", "מיטמא", "אבל", "מיטמא", "הוא", "למת", "מצוה"]) ∧
    (mayDefile true m = false ∧ mayDefile false true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 23).take 8 = ["לאחיו", "אינו", "מיטמא", "אבל", "מיטמא", "הוא", "למת", "מצוה"]) ∧
    (mayDefile true m = false ∧ mayDefile false m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.NaziriteAndTheMetMitzva
