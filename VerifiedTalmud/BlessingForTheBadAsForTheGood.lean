import VerifiedTalmud.Catalog
/-! 48b:11–12. The flags mark that good befell a person and that bad befell him. Rabbi Meir (written ר״מ) says one blesses over the bad as over the good. Rabbi Yehuda ben Beteira, who answers, is left unnamed because the catalog has two entries for him. He reads tova as the Torah and hatova as the building of Jerusalem: one teaching from each form. -/
namespace Talmud.BlessingForTheBadAsForTheGood
open Catalog

def paragraph11 : List String := ["ר\"מ", "אומר", "ומנין", "שכשם", "שמברך", "על", "הטובה", "כך", "מברך", "על", "הרעה", "ת\"ל", "אשר", "נתן", "לך", "ה'", "אלהיך", "דיינך", "בכל", "דין", "שדנך", "בין", "מדה", "טובה", "ובין", "מדה", "פורענות"]
def paragraph12 : List String := ["רבי", "יהודה", "בן", "בתירה", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "טובה", "הטובה", "טובה", "זו", "תורה", "וכן", "הוא", "אומר", "(משלי", "ד,", "ב)", "כי", "לקח", "טוב", "נתתי", "לכם", "הטובה", "זו", "בנין", "ירושלים", "וכן", "הוא", "אומר", "ההר", "הטוב", "הזה", "והלבנון:"]

def words : List String := paragraph11 ++ paragraph12
abbrev blesses (good bad : Bool) : Bool := good || bad
abbrev derived (tova hatova : Nat) : Nat := tova + hatova

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (g b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 8 = ["שכשם", "שמברך", "על", "הטובה", "כך", "מברך", "על", "הרעה"]) ∧
    (blesses g b = true ↔ g = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 53).take 4 = ["הטובה", "זו", "בנין", "ירושלים"]) ∧
    (derived 1 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlessingForTheBadAsForTheGood
