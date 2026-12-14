import VerifiedTalmud.Catalog
/-! 19b:5–7. The flags record that part of the lifting fell on the first day and part on the next. This is the answer the Gemara suggests could have been given about twilight. Rabbi Yose’s reply treats the objection as gaining nothing. The model checks the two cases in which the act does not straddle the boundary. -/
namespace Talmud.TwilightLiftingReply
open Catalog

def paragraph5 : List String := ["רבי", "יוסי", "אומר", "לא", "נחלקו", "כו':", "תניא", "אמר", "להן", "רבי", "יוסי", "דקדקתם", "אחרי"]
def paragraph6 : List String := ["מאי", "אמרי", "ליה", "דאמר", "להו", "דקדקתם", "אחרי", "הכי", "א\"ל", "הגביה", "בין", "השמשות", "מהו", "אמר", "להו", "דקדקתם", "אחרי"]
def paragraph7 : List String := ["ונימא", "להו", "מקצת", "הגבהה", "היתה", "מהיום", "ומקצתה", "למחר", "הכי", "נמי", "קאמר", "להו", "דקדקתם", "אחרי", "ולא", "העליתם", "בידכם", "כלום"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev oneDay (partToday partTomorrow : Bool) := !(partToday && partTomorrow)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 4 = ["אמר", "להן", "רבי", "יוסי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 22).take 4 = ["הגביה", "בין", "השמשות", "מהו"] ∧
     (words.drop 32).take 6 = ["מקצת", "הגבהה", "היתה", "מהיום", "ומקצתה", "למחר"]) ∧
    (oneDay a b = false ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 42).take 6 = ["דקדקתם", "אחרי", "ולא", "העליתם", "בידכם", "כלום"]) ∧
    (oneDay true false = true ∧ oneDay false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwilightLiftingReply
