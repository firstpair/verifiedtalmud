import VerifiedTalmud.Catalog
/-! 88a:1–2. Three baskets for a zuz. The first flag marks cheap dates, the second that they are harmful. Cheap harmless food would leave no excuse; cheap poison makes their Torah study praiseworthy. -/
namespace Talmud.DatesOfPumbedita
open Catalog

def paragraph1 : List String := ["תמרים", "ויעסקו", "בתורה", "עולא", "איקלע", "לפומבדיתא", "קריבו", "ליה", "טירינא", "דתמרי", "אמר", "להו", "כמה", "כי", "הני", "בזוזא", "אמרו", "ליה", "תלת", "בזוזא", "אמר", "מלא", "צנא", "דדובשא", "בזוזא", "ובבלאי", "לא", "עסקי", "באורייתא"]
def paragraph2 : List String := ["בליליא", "צערוהו", "אמר", "מלא", "צנא", "סמא", "דמותא", "בזוזא", "בבבל", "ובבלאי", "עסקי", "באורייתא"]

def words : List String := paragraph1 ++ paragraph2
abbrev basketsFor (zuz : Nat) : Nat := 3 * zuz
abbrev praiseworthy (cheapDates harmful : Bool) : Bool := !cheapDates || harmful

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 3).take 3 = ["עולא", "איקלע", "לפומבדיתא"]) else
  false

theorem textualCase (z : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 18).take 2 = ["תלת", "בזוזא"]) ∧
    (z = 1 → basketsFor z = 3) := by
  refine ⟨by decide, ?_⟩
  unfold basketsFor
  omega

theorem consequence (h : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 32).take 9 = ["מלא", "צנא", "סמא", "דמותא", "בזוזא", "בבבל", "ובבלאי", "עסקי", "באורייתא"]) ∧
    (praiseworthy true false = false ∧ praiseworthy true true = true ∧ praiseworthy false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.DatesOfPumbedita
