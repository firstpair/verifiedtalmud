import VerifiedTalmud.CatalogAdditions
/-! Sanhedrin 32b:10. Follow the sequence of named teachers.
The plural Sages at the end have a separate destination.
Group the two occurrences of Yehoshua by name alone. -/
namespace Talmud.SeekTeachers
open Catalog
def words : List String := ["ת\"ר", "צדק", "צדק", "תרדף", "הלך", "אחר", "חכמים", "לישיבה", "אחר", "ר'", "אליעזר", "ללוד", "אחר", "רבן", "יוחנן", "בן", "זכאי", "לברור", "חיל", "אחר", "רבי", "יהושע", "לפקיעין", "אחר", "רבן", "גמליאל", "ליבנא", "אחר", "רבי", "עקיבא", "לבני", "ברק", "אחר", "רבי", "מתיא", "לרומי", "אחר", "רבי", "חנניא", "בן", "תרדיון", "לסיכני", "אחר", "ר'", "יוסי", "לציפורי", "אחר", "רבי", "יהודה", "בן", "בתירה", "לנציבין", "אחר", "רבי", "יהושע", "לגולה", "אחר", "רבי", "לבית", "שערים", "אחר", "חכמים", "ללשכת", "הגזית:"]
def itinerary : List (Person × List String × List String) :=
  [(«rabbi-eliezer-b-hyrcanus», ["ר'", "אליעזר"], ["ללוד"]),
   («rabban-yochanan-b-zakkai», ["רבן", "יוחנן", "בן", "זכאי"], ["לברור", "חיל"]),
   («rabbi-yehoshua-b-hananyah», ["רבי", "יהושע"], ["לפקיעין"]),
   («rabban-gamliel», ["רבן", "גמליאל"], ["ליבנא"]),
   («rabbi-akiva», ["רבי", "עקיבא"], ["לבני", "ברק"]),
   («rabbi-mattia-b-heresh», ["רבי", "מתיא"], ["לרומי"]),
   («rabbi-hananyah-b-teradyon», ["רבי", "חנניא", "בן", "תרדיון"], ["לסיכני"]),
   («rabbi-yose-b-chalafta», ["ר'", "יוסי"], ["לציפורי"]),
   («yehuda-ben-beteira-unspecified», ["רבי", "יהודה", "בן", "בתירה"], ["לנציבין"]),
   («rabbi-yehoshua-b-hananyah», ["רבי", "יהושע"], ["לגולה"]),
   («rabi», ["רבי"], ["לבית", "שערים"])]

def stops : List (Person × String) :=
  itinerary.map fun e => (e.1, String.intercalate " " e.2.2)

def transcription : List String :=
  itinerary.flatMap fun e => ["אחר"] ++ e.2.1 ++ e.2.2

theorem repeated (p : Person) :
    words.drop 8 = transcription ++ ["אחר","חכמים","ללשכת","הגזית:"] ∧
    stops.length = 11 ∧
    (stops.map Prod.fst).eraseDups = [«rabbi-eliezer-b-hyrcanus», «rabban-yochanan-b-zakkai», «rabbi-yehoshua-b-hananyah», «rabban-gamliel», «rabbi-akiva», «rabbi-mattia-b-heresh», «rabbi-hananyah-b-teradyon», «rabbi-yose-b-chalafta», «yehuda-ben-beteira-unspecified», «rabi»] ∧
    ((∃ a b : String, (p,a) ∈ stops ∧ (p,b) ∈ stops ∧ a ≠ b) ↔ p = «rabbi-yehoshua-b-hananyah») := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  constructor
  · rintro ⟨a,b,h,k,n⟩
    have check : stops.all (fun x => stops.all (fun y =>
      decide (x.1 = y.1 → x.2 ≠ y.2 → x.1 = «rabbi-yehoshua-b-hananyah»))) = true := by decide
    have row := List.all_eq_true.mp check _ h
    have cell := List.all_eq_true.mp row _ k
    exact (of_decide_eq_true cell) rfl n
  · rintro rfl
    exact ⟨"לפקיעין","לגולה",by decide,by decide,by decide⟩

theorem sikni (p : Person) : (p,"לסיכני") ∈ stops ↔ p = «rabbi-hananyah-b-teradyon» := by
  constructor
  · intro h
    have check : stops.all (fun x => decide (x.2 = "לסיכני" → x.1 = «rabbi-hananyah-b-teradyon»)) = true := by decide
    exact (of_decide_eq_true (List.all_eq_true.mp check _ h)) rfl
  · rintro rfl
    decide

theorem neighbors :
    (stops.drop 4).take 3 = [(«rabbi-akiva»,"לבני ברק"), («rabbi-mattia-b-heresh»,"לרומי"),
      («rabbi-hananyah-b-teradyon»,"לסיכני")] ∧
    («rabbi-akiva»,"לבני ברק") ∈ stops ∧ («rabbi-hananyah-b-teradyon»,"לסיכני") ∈ stops := by decide

end Talmud.SeekTeachers
