import VerifiedTalmud.Catalog
/-! 2a:20–21. The flags mark Rabbi Akiva’s view and the years being properly ordered. For Rabbi Akiva early reading holds even now, so Rabbi Yehuda’s limit would be pointless. The flags mark early reading being allowed and a ban on reading before the fourteenth. Under the Rabbis it is allowed when the years are ordered, and that refutes Rabbi Yoḥanan’s ban. -/
namespace Talmud.VillagersReadEarlyWhenYearsAreOrdered
open Catalog

def paragraph20 : List String := ["רבי", "יהודה", "אליבא", "דמאן", "אילימא", "אליבא", "דר\"ע", "אפילו", "בזמן", "הזה", "איתא", "להאי", "תקנתא"]
def paragraph21 : List String := ["אלא", "לאו", "אליבא", "דרבנן", "ובזמן", "שהשנים", "כתיקנן", "וישראל", "שרויין", "על", "אדמתן", "מיהא", "קרינן", "תיובתא", "דרבי", "יוחנן", "תיובתא"]

def words : List String := paragraph20 ++ paragraph21
abbrev earlyReading (akivaView yearsOrdered : Bool) := akivaView || yearsOrdered
abbrev refuted (earlyAllowed yochananBan : Bool) := earlyAllowed && yochananBan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-akiva» then decide ((words.drop 6).take 1 = ["דר\"ע"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 2 = ["דרבי", "יוחנן"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 6 = ["אפילו", "בזמן", "הזה", "איתא", "להאי", "תקנתא"]) ∧
    (earlyReading true y = true ∧ earlyReading false false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 9 = ["ובזמן", "שהשנים", "כתיקנן", "וישראל", "שרויין", "על", "אדמתן", "מיהא", "קרינן"]) ∧
    (refuted (earlyReading false true) true = true ∧ refuted (earlyReading false false) b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.VillagersReadEarlyWhenYearsAreOrdered
