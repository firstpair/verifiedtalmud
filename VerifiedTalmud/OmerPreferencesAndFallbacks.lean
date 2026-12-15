import VerifiedTalmud.Catalog
/-! 71a:9. The inputs indicate availability of standing grain and moist grain. The outputs mark recourse to sheaves and dry grain. The pair tracks preferred timing and validity under the cited mishna, with other conditions held fixed. -/
namespace Talmud.OmerPreferencesAndFallbacks
open Catalog

def words : List String := ["מצות", "העומר", "לבא", "מן", "הקמה", "לא", "מצא", "יביא", "מן", "העמרים", "מצותו", "לבא", "מן", "הלח", "לא", "מצא", "יביא", "יבש", "מצותו", "לקצור", "בלילה", "נקצר", "ביום", "כשר", "ודוחה", "את", "השבת:"]

abbrev selection60 (standing fresh : Bool) := (!standing,!fresh)
abbrev timing60 (night : Bool) := (night,true)

theorem textualCase (s f : Bool) :
    ((words.drop 0).take 10 = ["מצות", "העומר", "לבא", "מן", "הקמה", "לא", "מצא", "יביא", "מן", "העמרים"] ∧
     (words.drop 10).take 8 = ["מצותו", "לבא", "מן", "הלח", "לא", "מצא", "יביא", "יבש"]) ∧
    (selection60 s f = (true,true) ↔ s = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (n : Bool) :
    ((words.drop 18).take 6 = ["מצותו", "לקצור", "בלילה", "נקצר", "ביום", "כשר"]) ∧
    (timing60 n = (false,true) ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.OmerPreferencesAndFallbacks
