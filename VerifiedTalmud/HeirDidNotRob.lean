import VerifiedTalmud.Catalog
/-! 104b:9. The flag says whether the heir himself robbed. He did not rob or exploit. -/
namespace Talmud.HeirDidNotRob
open Catalog

def words : List String := ["הוא", "ולא", "אביו", "אביו", "ולא", "הוא", "הוא", "ואביו", "מנין", "ת\"ל", "(ויקרא", "ה,", "כג)", "אשר", "גזל", "ואשר", "עשק", "והוא", "לא", "גזל", "ולא", "עשק"]

abbrev pays2874 (robbed : Bool) : Bool := robbed

theorem textualCase  :
    ((words.drop 0).take 9 = ["הוא", "ולא", "אביו", "אביו", "ולא", "הוא", "הוא", "ואביו", "מנין"]) ∧
    (pays2874 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 5 = ["והוא", "לא", "גזל", "ולא", "עשק"]) ∧
    (pays2874 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeirDidNotRob
