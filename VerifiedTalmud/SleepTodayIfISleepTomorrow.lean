import VerifiedTalmud.Catalog
/-! 15a:5–6. If he did not sleep today, sleeping tomorrow violates nothing; so the mishna must speak of one who slept today. The first flag is sleeping today; the second sleeping tomorrow. The mishna means that if he did sleep today, he must not sleep tomorrow; it does not permit sleeping today in the first place. -/
namespace Talmud.SleepTodayIfISleepTomorrow
open Catalog

def paragraph5 : List String := ["אלא", "פשיטא", "דאמר", "קונם", "עיני", "בשינה", "היום", "אם", "אישן", "למחר", "ואי", "לא", "ניים", "היום", "כי", "ניים", "למחר", "מאי", "בל", "יחל", "דברו", "איכא", "אלא", "לאו", "בדניים", "אלמא", "איתיה", "דניים", "ותיובתא", "דרב", "יהודה"]
def paragraph6 : List String := ["כי", "קתני", "דאי", "ניים"]

def words : List String := paragraph5 ++ paragraph6
abbrev breaksVow (sleptToday sleepsTomorrow : Bool) := sleptToday && sleepsTomorrow

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 29).take 2 = ["דרב", "יהודה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 10).take 12 = ["ואי", "לא", "ניים", "היום", "כי", "ניים", "למחר", "מאי", "בל", "יחל", "דברו", "איכא"]) ∧
    (breaksVow false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 31).take 4 = ["כי", "קתני", "דאי", "ניים"]) ∧
    (breaksVow true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SleepTodayIfISleepTomorrow
