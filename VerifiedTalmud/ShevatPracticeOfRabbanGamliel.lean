import VerifiedTalmud.Catalog
/-! 14b:7–9. School 0 is Beit Shammai (the first of Shevat), 1 Beit Hillel (the fifteenth). Rabbi Akiva followed the practice of Rabban Gamliel and Rabbi Eliezer, who on the first of Shevat acted as Beit Shammai. It was the fifteenth of Shevat, not the first, and the practice was Rabban Gamliel’s and Rabbi Eliezer’s, not the schools’. So the day agrees with Beit Hillel. Ravina has two catalog entries and is not linked. -/
namespace Talmud.ShevatPracticeOfRabbanGamliel
open Catalog

def paragraph7 : List String := ["ר'", "יוסי", "בר", "יהודה", "אומר", "לא", "מנהג", "ב\"ש", "וב\"ה", "נהג", "בה", "אלא", "מנהג", "ר\"ג", "ורבי", "אליעזר", "נהג", "בה", "באחד", "בשבט", "כבית", "שמאי", "נהג", "בה"]
def paragraph8 : List String := ["א\"ר", "חנינא", "ואיתימא", "ר'", "חנניא", "הכא", "באתרוג", "שחנטו", "פירותיו", "קודם", "ט\"ו", "דאידך", "שבט", "עסקינן", "ובדין", "הוא", "אפילו", "קודם", "לכן", "ומעשה", "שהיה", "כך", "היה"]
def paragraph9 : List String := ["רבינא", "אמר", "כרוך", "ותני", "לא", "אחד", "בשבט", "היה", "אלא", "ט\"ו", "בשבט", "היה", "ולא", "מנהג", "בית", "שמאי", "ובית", "הלל", "נהג", "בה", "אלא", "מנהג", "רבן", "גמליאל", "ור'", "אליעזר", "נהג", "בה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev newYear (school : Nat) : Nat := if school = 0 then 1 else 15
abbrev followsShammai (pickedDay : Nat) (gamlielPractice : Bool) : Bool := gamlielPractice && decide (pickedDay = newYear 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 0).take 5 = ["ר'", "יוסי", "בר", "יהודה", "אומר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 14).take 3 = ["ורבי", "אליעזר", "נהג"]) else
  if p = «rabban-gamliel» then decide ((words.drop 68).take 3 = ["מנהג", "רבן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 18).take 6 = ["באחד", "בשבט", "כבית", "שמאי", "נהג", "בה"]) ∧
    (newYear 0 = 1 ∧ newYear 1 = 15 ∧ followsShammai 1 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 51).take 8 = ["לא", "אחד", "בשבט", "היה", "אלא", "ט\"ו", "בשבט", "היה"]) ∧
    (followsShammai 15 true = false ∧ newYear 1 = 15) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShevatPracticeOfRabbanGamliel
