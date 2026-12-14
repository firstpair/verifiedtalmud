import VerifiedTalmud.Catalog
/-! 11a:9–10. Months are numbered from Nisan (1) to Tishrei (7); the flag marks Rabbi Eliezer’s view. For Rabbi Yehoshua it is Nisan. He reads it as people mighty in mitzvot, so it does not prove a Tishrei birth, which is Rabbi Eliezer’s view. Rabbi Eliezer is not named in these two paragraphs. -/
namespace Talmud.PatriarchsBornInNisan
open Catalog

def paragraph9 : List String := ["ר'", "יהושע", "אומר", "מנין", "שבניסן", "נולדו", "אבות", "שנאמר", "(מלכים", "א", "ו,", "א)", "ויהי", "בשמונים", "שנה", "וארבע", "מאות", "שנה", "לצאת", "בני", "ישראל", "מארץ", "מצרים", "בשנה", "הרביעית", "בחדש", "זיו", "בירח", "שנולדו", "בו", "זיותני", "עולם"]
def paragraph10 : List String := ["(ואידך", "נמי", "הכתיב)", "בירח", "האיתנים", "התם", "דתקיפי", "במצות"]

def words : List String := paragraph9 ++ paragraph10
abbrev bornIn (eliezerView : Bool) (month : Nat) : Bool := month == (if eliezerView then 7 else 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 0).take 3 = ["ר'", "יהושע", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 3).take 4 = ["מנין", "שבניסן", "נולדו", "אבות"]) ∧
    (bornIn false 1 = true ∧ bornIn false 7 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 37).take 3 = ["התם", "דתקיפי", "במצות"]) ∧
    (bornIn true 7 = true ∧ bornIn true 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PatriarchsBornInNisan
