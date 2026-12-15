import VerifiedTalmud.Catalog
/-! 39a:13. When God said “you shall not take the name in vain”; the Gemara notes that all ten were given at Sinai. All ten commandments were given at Sinai, so that alone cannot single out the oath. -/
namespace Talmud.TheWorldTrembledAtTheOath
open Catalog

def words : List String := ["אמר", "מר", "אומרין", "לו", "הוי", "יודע", "שכל", "העולם", "כולו", "נזדעזע", "בשעה", "שאמר", "הקב\"ה", "לא", "תשא", "את", "שם", "ה'", "אלהיך", "לשוא", "מ\"ט", "אילימא", "משום", "דאתיהב", "בסיני", "עשר", "דברות", "נמי", "אתיהב"]

abbrev trembled (atSinai tenCommandments : Nat) : Bool := decide (atSinai = 1) && decide (tenCommandments = 10)

theorem textualCase  :
    ((words.drop 6).take 6 = ["שכל", "העולם", "כולו", "נזדעזע", "בשעה", "שאמר"]) ∧
    (trembled 1 10 = true ∧ trembled 1 9 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 5 = ["בסיני", "עשר", "דברות", "נמי", "אתיהב"]) ∧
    (trembled 2 10 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheWorldTrembledAtTheOath
