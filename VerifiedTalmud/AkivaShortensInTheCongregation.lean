import VerifiedTalmud.Catalog
/-! 31a:18–20. Rabbi Yehuda reports that with the congregation he shortened his prayer so as not to burden them, and alone he prolonged it; the flag marks praying with the congregation. Rabbi Ḥiyya bar Abba adds that one should pray in a house with windows. Daniel’s practice shows one does not pray all day: three times a day. -/
namespace Talmud.AkivaShortensInTheCongregation
open Catalog

def paragraph18 : List String := ["תניא", "א\"ר", "יהודה", "כך", "היה", "מנהגו", "של", "ר\"ע", "כשהיה", "מתפלל", "עם", "הצבור", "היה", "מקצר", "ועולה", "מפני", "טורח", "צבור", "וכשהיה", "מתפלל", "בינו", "לבין", "עצמו", "אדם", "מניחו", "בזוית", "זו", "ומוצאו", "בזוית", "אחרת", "וכל", "כך", "למה", "מפני", "כריעות", "והשתחויות:"]
def paragraph19 : List String := ["א\"ר", "חייא", "בר", "אבא", "לעולם", "יתפלל", "אדם", "בבית", "שיש", "בו", "חלונות", "שנאמר", "(דניאל", "ו,", "יא)", "וכוין", "פתיחן", "ליה", "וגו'"]
def paragraph20 : List String := ["יכול", "יתפלל", "אדם", "כל", "היום", "כלו", "כבר", "מפורש", "על", "ידי", "דניאל", "(דניאל", "ו,", "יא)", "וזמנין", "תלתא", "וגו'"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev shortens (withCongregation : Bool) : Bool := withCongregation
abbrev timesDaily : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["א\"ר", "יהודה"]) else
  if p = «rabbi-akiva» then decide ((words.drop 6).take 2 = ["של", "ר\"ע"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 36).take 4 = ["א\"ר", "חייא", "בר", "אבא"]) else
  if p = «daniel» then decide ((words.drop 63).take 3 = ["על", "ידי", "דניאל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «daniel» = true ∧
     (words.drop 12).take 6 = ["היה", "מקצר", "ועולה", "מפני", "טורח", "צבור"]) ∧
    (shortens true = true ∧ shortens false = false ∧ shortens c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «daniel» = true ∧
     (words.drop 61).take 5 = ["כבר", "מפורש", "על", "ידי", "דניאל"]) ∧
    (timesDaily = 3 ∧ timesDaily < 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaShortensInTheCongregation
