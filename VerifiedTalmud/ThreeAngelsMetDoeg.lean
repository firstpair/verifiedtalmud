import VerifiedTalmud.Catalog
/-! 106b:19. The flags mark the three blows: forgetting his learning, burning his soul, scattering his dust. Each angel brings one blow. -/
namespace Talmud.ThreeAngelsMetDoeg
open Catalog

def words : List String := ["א\"ר", "יוחנן", "שלשה", "מלאכי", "חבלה", "נזדמנו", "לו", "לדואג", "אחד", "ששכח", "תלמודו", "ואחד", "ששרף", "נשמתו", "ואחד", "שפיזר", "עפרו", "בבתי", "כנסיות", "ובבתי", "מדרשות"]

abbrev blows (forgot burned scattered : Bool) : Nat := (if forgot then 1 else 0) + (if burned then 1 else 0) + (if scattered then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «doeg» then decide ((words.drop 7).take 1 = ["לדואג"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «doeg» = true ∧
     (words.drop 2).take 6 = ["שלשה", "מלאכי", "חבלה", "נזדמנו", "לו", "לדואג"]) ∧
    (blows true true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (forgot burned : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «doeg» = true ∧
     (words.drop 14).take 5 = ["ואחד", "שפיזר", "עפרו", "בבתי", "כנסיות"]) ∧
    (forgot = 1 → burned = 1 → forgot + burned + 1 = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeAngelsMetDoeg
