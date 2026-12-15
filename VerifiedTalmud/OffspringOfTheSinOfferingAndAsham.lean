import VerifiedTalmud.Catalog
/-! 25a:5–6. The flag marks the offspring of a sin-offering or the substitute of a guilt-offering. These are not sacrificed. The first flag marks Rabbi Akiva’s view, the second the guilt-offering. It is a guilt-offering means it alone, as it is, so for him the guilt-offering needs no further verse, while Rabbi Yishmael needs one. -/
namespace Talmud.OffspringOfTheSinOfferingAndAsham
open Catalog

def paragraph5 : List String := ["לומר", "לך", "כדרך", "שאתה", "נוהג", "בעולה", "נהוג", "בתמורתה", "כדרך", "שאתה", "נוהג", "בשלמים", "נהוג", "בולדיהם", "יכול", "אף", "ולד", "חטאת", "ותמורת", "אשם", "כן", "ת\"ל", "רק", "דברי", "ר'", "ישמעאל"]
def paragraph6 : List String := ["ר\"ע", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "אשם", "הוא", "בהוייתו", "יהא"]

def words : List String := paragraph5 ++ paragraph6
abbrev sacrificed (offspringOfSin : Bool) : Bool := !offspringOfSin
abbrev needsVerse (akiva asham : Bool) : Bool := !(akiva && asham)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 24).take 2 = ["ר'", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 26).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 14).take 9 = ["יכול", "אף", "ולד", "חטאת", "ותמורת", "אשם", "כן", "ת\"ל", "רק"]) ∧
    (sacrificed true = false ∧ sacrificed false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 33).take 4 = ["אשם", "הוא", "בהוייתו", "יהא"]) ∧
    (needsVerse true true = false ∧ needsVerse false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.OffspringOfTheSinOfferingAndAsham
