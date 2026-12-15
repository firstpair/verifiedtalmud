import VerifiedTalmud.Catalog
/-! 33b:1–2. The mishna: two courtyards of two houses each count as houses of courtyards even if surrounded by a wall since the days of Joshua son of Nun. The first flag marks such a wall, the second two courtyards of two houses; only the second matters. The baraita sets the minimum at two houses and two courtyards. The model checks both counts. -/
namespace Talmud.CourtyardHousesWalledSinceJoshua
open Catalog

def paragraph1 : List String := ["מתני׳", "ואלו", "הן", "בתי", "החצרים", "שני", "חצרים", "של", "שני", "בתים", "אף", "על", "פי", "שמוקפת", "חומה", "מימות", "יהושע", "בן", "נון", "הרי", "הן", "כבתי", "חצרים:"]
def paragraph2 : List String := ["גמ׳", "תנו", "רבנן", "ממשמע", "שנאמר", "(ויקרא", "כה,", "לא)", "בתי", "החצרים", "איני", "יודע", "שאין", "להם", "חומה", "מה", "תלמוד", "לאמר", "אשר", "אין", "להם", "חומה", "אף", "על", "פי", "שיש", "להם", "חומה", "כמי", "שאין", "להם", "חומה", "וכמה", "בתים", "שנים", "חצירות", "שנים", "שתי", "חצירות", "של", "שני", "בתים"]

def words : List String := paragraph1 ++ paragraph2
abbrev countsUnwalled (p : Person) (walledSinceJoshua twoByTwo : Bool) : Bool := decide (p = «joshua») && twoByTwo
abbrev enough (courtyards houses : Nat) : Bool := decide (2 ≤ courtyards ∧ 2 ≤ houses)

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 16).take 3 = ["יהושע", "בן", "נון"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «joshua» = true ∧
     (words.drop 5).take 14 = ["שני", "חצרים", "של", "שני", "בתים", "אף", "על", "פי", "שמוקפת", "חומה", "מימות", "יהושע", "בן", "נון"]) ∧
    (countsUnwalled «joshua» w true = true ∧ countsUnwalled «joshua» w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «joshua» = true ∧
     (words.drop 55).take 5 = ["וכמה", "בתים", "שנים", "חצירות", "שנים"]) ∧
    (enough 2 2 = true ∧ enough 2 1 = false ∧ enough 1 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CourtyardHousesWalledSinceJoshua
