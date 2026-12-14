import VerifiedTalmud.Catalog
/-! 26a:2–3. From its midpoint outward they are the finder’s, inward the homeowner’s; the first flag marks an item with a handle or laces, which the mishna does not discuss. A knife follows its handle and a purse its laces: where the handle points, not the midpoint, decides. -/
namespace Talmud.KnifeFollowsTheHandle
open Catalog

def paragraph2 : List String := ["בכותל", "חדש", "מחציו", "ולחוץ", "שלו", "מחציו", "ולפנים", "של", "בעל", "הבית:"]
def paragraph3 : List String := ["אמר", "רב", "אשי", "סכינא", "בתר", "קתא", "וכיסא", "בתר", "שנציה"]

def words : List String := paragraph2 ++ paragraph3
abbrev finderKeeps (marked handleOut midOut : Bool) : Bool := if marked then handleOut else midOut

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 11).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (h m : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 2).take 3 = ["מחציו", "ולחוץ", "שלו"]) ∧
    (finderKeeps false h m = m) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases m <;> decide

theorem consequence (h m : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 13).take 3 = ["סכינא", "בתר", "קתא"]) ∧
    (finderKeeps true h m = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases m <;> decide

end Talmud.KnifeFollowsTheHandle
