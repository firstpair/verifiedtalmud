import VerifiedTalmud.Catalog
/-! 18b:2–4. The flags record whether night counts as premature and whether we are at night. If night is not premature he is fit at night. The same definitions tie the two together: the new naziriteship takes effect exactly when he is fit for offerings. Rav Adda bar Ahava is not linked because the catalog has two Sages of that name. -/
namespace Talmud.NightAndPurityNaziriteship
open Catalog

def paragraph2 : List String := ["ורב", "חסדא", "מאי", "דוחקיה", "לאוקמיה", "כר'", "יוסי", "ברבי", "יהודה", "לוקמה", "כגון", "דנטמא", "דחזיא", "בליל", "שמיני", "ורבי", "היא"]
def paragraph3 : List String := ["מדלא", "מוקים", "לה", "כרבי", "לימא", "קסבר", "ליליא", "לאו", "מחוסר", "זמן", "הוא"]
def paragraph4 : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "הא", "בהא", "תליא", "אי", "אמרת", "ליליא", "מחוסר", "זמן", "אימת", "מיחזי", "לקרבן", "לצפרא", "נזירות", "נמי", "לא", "חיילא", "עד", "צפרא", "ואי", "אמרת", "ליליא", "אינו", "מחוסר", "זמן", "נזירות", "טהרה", "חיילא", "מאורתא:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev fitForOffering (nightPremature atNight : Bool) := !(nightPremature && atNight)
abbrev purityStarts (nightPremature atNight : Bool) := fitForOffering nightPremature atNight

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 2 = ["ורב", "חסדא"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 6).take 3 = ["יוסי", "ברבי", "יהודה"]) else
  if p = «rabi» then decide ((words.drop 15).take 2 = ["ורבי", "היא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 23).take 5 = ["ליליא", "לאו", "מחוסר", "זמן", "הוא"]) ∧
    (fitForOffering false t = true ∧ fitForOffering true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (p n : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 57).take 4 = ["נזירות", "טהרה", "חיילא", "מאורתא:"]) ∧
    (purityStarts p n = fitForOffering p n ∧ purityStarts true true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases n <;> decide

end Talmud.NightAndPurityNaziriteship
