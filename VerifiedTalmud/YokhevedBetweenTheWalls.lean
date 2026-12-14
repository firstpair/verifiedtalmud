import VerifiedTalmud.Catalog
/-! 120a:1. Read the number as written, a hundred and thirty. Use instants for conception, birth and entry, with the birth no later than the entry as the place between the walls suggests. -/
namespace Talmud.YokhevedBetweenTheWalls
open Catalog

def words : List String := ["אפשר", "בת", "מאה", "ושלשים", "שנה", "וקרא", "לה", "בת", "דאמר", "ר'", "חמא", "בר", "חנינא", "זו", "יוכבד", "שהורתה", "בדרך", "ונולדה", "בין", "החומות", "דכתיב", "(במדבר", "כו,", "נט)", "אשר", "ילדה", "אותה", "ללוי", "במצרים"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 10).take 3 = ["חמא", "בר", "חנינא"]) else
  if p = «yokheved» then decide ((words.drop 14).take 1 = ["יוכבד"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «yokheved» = true ∧
     (words.drop 1).take 4 = ["בת", "מאה", "ושלשים", "שנה"]) ∧
    (a = 100 → b = 30 → a + b = 130) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c b e : Nat) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «yokheved» = true ∧
     (words.drop 15).take 5 = ["שהורתה", "בדרך", "ונולדה", "בין", "החומות"]) ∧
    (c < b → b ≤ e → c < e) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.YokhevedBetweenTheWalls
