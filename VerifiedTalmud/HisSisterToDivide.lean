import VerifiedTalmud.Catalog
/-! 3a:6. The flag says whether she is both father’s and mother’s sister. To divide. -/
namespace Talmud.HisSisterToDivide
open Catalog

def words : List String := ["ורבנן", "דנפקא", "להון", "מן", "אחותו", "דרישא", "ור'", "יצחק", "סבר", "אחותו", "דרישא", "אורחיה", "דקרא", "היא", "ומפיק", "לחלק", "מאחותו", "דסיפיה", "דקרא", "לחלק", "על", "אחותו", "שהיא", "אחות", "אביו", "ושהיא", "אחות", "אמו"]

abbrev separate3343 (fatherAndMother : Bool) : Bool := fatherAndMother

theorem textualCase  :
    ((words.drop 0).take 6 = ["ורבנן", "דנפקא", "להון", "מן", "אחותו", "דרישא"]) ∧
    (separate3343 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 9 = ["לחלק", "על", "אחותו", "שהיא", "אחות", "אביו", "ושהיא", "אחות", "אמו"]) ∧
    (separate3343 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HisSisterToDivide
