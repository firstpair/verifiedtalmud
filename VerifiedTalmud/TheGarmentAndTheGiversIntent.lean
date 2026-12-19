import VerifiedTalmud.Catalog
/-! 78b:10. Rabbi Shimon ben Elazar reports Rabbi Meir. Model suspicion as an additional condition of publicity. When nobody notices a substitution, only departure from instructions remains. Take the explicit reason as controlling for a choice between two specified garments. Each switch qualifies and neither purchase as instructed does. -/
namespace Talmud.TheGarmentAndTheGiversIntent
open Catalog

def words : List String := ["אם", "כן", "ליתני", "מפני", "החשד", "מאי", "מפני", "שמעביר", "על", "דעתו", "של", "בעל", "הבית", "שמע", "מינה", "משום", "דשני", "הוא", "וכל", "המעביר", "על", "דעת", "של", "בעל", "הבית", "נקרא", "גזלן"]

def context78bp8 : List String := ["אלא", "הא", "ר'", "מאיר", "דתניא", "רבי", "שמעון", "בן", "אלעזר", "אומר", "משום", "ר\"מ", "הנותן", "דינר", "לעני", "ליקח", "לו", "חלוק", "לא", "יקח", "בו", "טלית", "טלית", "לא", "יקח", "בו", "חלוק", "מפני", "שמעביר", "על", "דעתו", "של", "בעל", "הבית"]
def context78bp9 : List String := ["ודלמא", "שאני", "התם", "דאתו", "למיחשדיה", "דאמרי", "אינשי", "אמר", "פלניא", "זבנינא", "ליה", "לבושא", "לפלוני", "עניא", "ולא", "זבן", "ליה", "אי", "נמי", "זבנינא", "ליה", "גלימא", "ולא", "זבן", "ליה"]
def departed (askedCoat boughtCoat : Bool) := askedCoat != boughtCoat
def preventSuspicion (departed noticed : Bool) := departed && noticed
def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context78bp8.drop 10).take 2 = ["משום", "ר\"מ"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((context78bp8.drop 5).take 4 = ["רבי", "שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (a b seen : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 2).take 3 = ["ליתני", "מפני", "החשד"] ∧
     (words.drop 5).take 8 = ["מאי", "מפני", "שמעביר", "על", "דעתו", "של", "בעל", "הבית"]) ∧
    (((context78bp8.drop 15).take 12 = ["ליקח", "לו", "חלוק", "לא", "יקח", "בו", "טלית", "טלית", "לא", "יקח", "בו", "חלוק"] ∧ (context78bp9.drop 3).take 2 = ["דאתו", "למיחשדיה"]) ∧ (departed a b ≠ preventSuspicion (departed a b) seen ↔ a ≠ b ∧ seen = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases seen <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 15).take 3 = ["משום", "דשני", "הוא"] ∧
     (words.drop 18).take 9 = ["וכל", "המעביר", "על", "דעת", "של", "בעל", "הבית", "נקרא", "גזלן"]) ∧
    (((context78bp8.drop 15).take 12 = ["ליקח", "לו", "חלוק", "לא", "יקח", "בו", "טלית", "טלית", "לא", "יקח", "בו", "חלוק"] ∧ (context78bp9.drop 3).take 2 = ["דאתו", "למיחשדיה"]) ∧ (departed a b = departed b a ∧ (departed a b = false ↔ a = b))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheGarmentAndTheGiversIntent
