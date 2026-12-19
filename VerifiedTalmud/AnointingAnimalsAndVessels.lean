import VerifiedTalmud.Catalog
/-! 6b:19. The flag says whether a living person is anointed. They are persons; the Gemara asks. -/
namespace Talmud.AnointingAnimalsAndVessels
open Catalog

def words : List String := ["והסך", "בשמן", "המשחה:", "ת\"ר", "הסך", "בשמן", "המשחה", "לבהמה", "וכלים", "פטור", "לעובדי", "כוכבים", "ולמתים", "פטור", "בשלמא", "בהמה", "וכלים", "דכתיב", "(שמות", "ל,", "לב)", "על", "בשר", "אדם", "לא", "ייסך", "ובהמה", "וכלים", "לאו", "אדם", "הוא", "מתים", "נמי", "פטור", "דכיון", "דמית", "ליה", "מת", "מיקרי", "ולאו", "אדם", "אלא", "עובדי", "כוכבים", "אמאי", "פטור", "הא", "אדם", "נינהו"]

abbrev liable3507 (person : Bool) : Bool := person

theorem textualCase  :
    ((words.drop 4).take 6 = ["הסך", "בשמן", "המשחה", "לבהמה", "וכלים", "פטור"]) ∧
    (liable3507 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 41).take 8 = ["אלא", "עובדי", "כוכבים", "אמאי", "פטור", "הא", "אדם", "נינהו"]) ∧
    (liable3507 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnointingAnimalsAndVessels
