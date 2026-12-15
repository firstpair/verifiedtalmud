import VerifiedTalmud.Catalog
/-! 9a:17–18. Model the reply’s like-kind explanation only for the disputed boundary area. In this contrast the area combines with the karmelit alone. The result concerns the boundary case. -/
namespace Talmud.TheAlleyAndItsAdjoiningDomain
open Catalog

def paragraph17 : List String := ["ורבא", "התם", "נמי", "דפתוח", "לכרמלית"]
def paragraph18 : List String := ["אבל", "לרה\"ר", "מאי", "שרי", "יציבא", "בארעא", "וגיורא", "בשמי", "שמיא", "אין", "מצא", "מין", "את", "מינו", "וניעור"]

def words : List String := paragraph17 ++ paragraph18
inductive Domain where | karmelit | publicSpace deriving DecidableEq
abbrev joinsLike (d : Domain) := d = .karmelit
abbrev permitted (d : Domain) := ¬ joinsLike d

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["ורבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["ורבא", "התם", "נמי", "דפתוח", "לכרמלית"]) ∧
    (joinsLike .karmelit ∧ ¬ permitted .karmelit) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Domain) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 4 = ["אבל", "לרה\"ר", "מאי", "שרי"] ∧
     (words.drop 14).take 6 = ["אין", "מצא", "מין", "את", "מינו", "וניעור"]) ∧
    (permitted d ↔ d = .publicSpace) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheAlleyAndItsAdjoiningDomain
