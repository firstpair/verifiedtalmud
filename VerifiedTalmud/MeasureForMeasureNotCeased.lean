import VerifiedTalmud.Catalog
/-! 8b:11–12. The first flag marks how a person measures others, the second that he is measured the same way; the mishna joins them. The first flag marks that court-imposed measures ceased, the second heavenly punishment; the heavenly measure remains. -/
namespace Talmud.MeasureForMeasureNotCeased
open Catalog

def paragraph11 : List String := ["מתני׳", "במדה", "שאדם", "מודד", "בה", "מודדין", "לו", "היא", "קשטה", "את", "עצמה", "לעבירה", "המקום", "נוולה", "היא", "גלתה", "את", "עצמה", "לעבירה", "המקום", "גלה", "עליה", "בירך", "התחילה", "בעבירה", "תחילה", "ואחר", "כך", "הבטן", "לפיכך", "תלקה", "הירך", "תחילה", "ואחר", "כך", "הבטן", "ושאר", "כל", "הגוף", "לא", "פלט"]
def paragraph12 : List String := ["גמ׳", "אמר", "רב", "יוסף", "אף", "על", "גב", "דמדה", "בטילה", "במדה", "לא", "בטיל"]

def words : List String := paragraph11 ++ paragraph12
abbrev measured (measuresOthers sameMeasure : Bool) : Bool := measuresOthers && sameMeasure
abbrev stillApplies (courtsCeased heavenly : Bool) : Bool := heavenly

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 44).take 1 = ["יוסף"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 1).take 6 = ["במדה", "שאדם", "מודד", "בה", "מודדין", "לו"]) ∧
    (measured true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 45).take 8 = ["אף", "על", "גב", "דמדה", "בטילה", "במדה", "לא", "בטיל"]) ∧
    (stillApplies true true = true ∧ stillApplies c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MeasureForMeasureNotCeased
