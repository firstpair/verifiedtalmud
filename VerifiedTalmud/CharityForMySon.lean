import VerifiedTalmud.Catalog
/-! 8a:18. The flag says whether self-interest is mixed in. Giving for his son’s life is still charity. -/
namespace Talmud.CharityForMySon
open Catalog

def words : List String := ["וכה\"ג", "לאו", "מצוה", "הוא", "והתניא", "האומר", "סלע", "זו", "לצדקה", "בשביל", "שיחיה", "בני", "או", "שאהיה", "בן", "העוה\"ב"]

abbrev mitzva2549 (selfInterest : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["וכה\"ג", "לאו", "מצוה", "הוא"]) ∧
    (mitzva2549 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 7 = ["האומר", "סלע", "זו", "לצדקה", "בשביל", "שיחיה", "בני"]) ∧
    (mitzva2549 true = true ∧ mitzva2549 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CharityForMySon
