import VerifiedTalmud.Catalog
/-! 29b:17. For Ilfa, the first clause concerns two services and so does the latter. The flag marks the latter clause. For Rabbi Yoḥanan the first clause concerns two services but the latter one service, an uneven reading. The flag marks the latter clause. -/
namespace Talmud.IlfaAndRabbiYochananOnTwoServices
open Catalog

def words : List String := ["בשלמא", "לאילפא", "מדרישא", "בשתי", "עבודות", "סיפא", "נמי", "בשתי", "עבודות", "אלא", "לרבי", "יוחנן", "רישא", "בשתי", "עבודות", "וסיפא", "בעבודה", "אחת"]

abbrev servicesIn (p : Person) (latterClause : Bool) : Nat := if decide (p = «rabbi-yochanan-b-napacha») && latterClause then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «ilfa» then decide ((words.drop 1).take 1 = ["לאילפא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «ilfa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["בשלמא", "לאילפא", "מדרישא", "בשתי", "עבודות"]) ∧
    (servicesIn «ilfa» l = 2) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «ilfa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 9 = ["אלא", "לרבי", "יוחנן", "רישא", "בשתי", "עבודות", "וסיפא", "בעבודה", "אחת"]) ∧
    (servicesIn «rabbi-yochanan-b-napacha» true = 1 ∧ servicesIn «rabbi-yochanan-b-napacha» false = 2) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.IlfaAndRabbiYochananOnTwoServices
