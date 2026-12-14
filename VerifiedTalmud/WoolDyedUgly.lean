import VerifiedTalmud.Catalog
/-! 100b:1–2. The arguments are the enhancement and the dyer’s expense: if the enhancement exceeds the expense he pays the expense, otherwise the enhancement, the lesser of the two. He pays only the enhancement: enhancement 30 against expense 20 gives 20, enhancement 10 against expense 20 gives 10. -/
namespace Talmud.WoolDyedUgly
open Catalog

def paragraph1 : List String := ["אומר", "לו", "גדור", "נפרצה", "אומר", "לו", "גדור", "נתייאש", "ממנה", "ולא", "גדרה", "ה\"ז", "קידש", "וחייב", "באחריותו:"]
def paragraph2 : List String := ["מתני׳", "הנותן", "צמר", "לצבע", "והקדיחו", "יורה", "נותן", "לו", "דמי", "צמרו", "צבעו", "כאור", "אם", "השבח", "יתר", "על", "היציאה", "נותן", "לו", "את", "היציאה", "ואם", "היציאה", "יתירה", "על", "השבח", "נותן", "לו", "את", "השבח"]

def words : List String := paragraph1 ++ paragraph2
abbrev pay (gain cost : Nat) : Nat := if gain < cost then gain else cost

theorem textualCase (g c : Nat) :
    ((words.drop 27).take 9 = ["אם", "השבח", "יתר", "על", "היציאה", "נותן", "לו", "את", "היציאה"]) ∧
    (pay g c ≤ c ∧ pay g c ≤ g) := by
  refine ⟨by decide, ?_⟩
  unfold pay
  split <;> omega

theorem consequence  :
    ((words.drop 36).take 9 = ["ואם", "היציאה", "יתירה", "על", "השבח", "נותן", "לו", "את", "השבח"]) ∧
    (pay 30 20 = 20 ∧ pay 10 20 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WoolDyedUgly
