import VerifiedTalmud.Catalog
/-! 4b:13. The flags mark that the two days are those of Rosh HaShana and that the egg was laid on the other day. Rav and Shmuel both prohibit it on the second day. The flags mark the original practice and that the witnesses came late in the day. Initially testimony was accepted all day; the later restriction, cited from the mishna in the following words, is modeled only as the alternative to the original practice. -/
namespace Talmud.EggOfTwoNewYearDays
open Catalog

def words : List String := ["אתמר", "שני", "ימים", "טובים", "של", "ראש", "השנה", "רב", "ושמואל", "דאמרי", "תרוייהו", "נולדה", "בזה", "אסורה", "בזה", "דתנן", "בראשונה", "היו", "מקבלין", "עדות", "החדש", "כל", "היום", "(כולו)", "פעם", "אחת", "נשתהו", "העדים", "לבא"]

abbrev eggPermitted (roshHashana laidOnOtherDay : Bool) : Bool := !(roshHashana && laidOnOtherDay)
abbrev acceptedLate (initially afternoon : Bool) : Bool := initially || !afternoon

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 7).take 3 = ["רב", "ושמואל", "דאמרי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 3 = ["ושמואל", "דאמרי", "תרוייהו"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 4 = ["נולדה", "בזה", "אסורה", "בזה"]) ∧
    (eggPermitted true true = false ∧ eggPermitted false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 7 = ["בראשונה", "היו", "מקבלין", "עדות", "החדש", "כל", "היום"]) ∧
    (acceptedLate true a = true ∧ acceptedLate false true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.EggOfTwoNewYearDays
