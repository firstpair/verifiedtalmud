import VerifiedTalmud.Catalog
/-! 26b:15. The first flag marks that arkablin counts as a bitter herb, the second that it is eaten on Passover; the mishna says one fulfils the obligation with it. The first flag marks a fibre, the second that it wraps around the date palm; Reish Lakish identifies arkablin as such a fibre. -/
namespace Talmud.ArkablinBitterHerb
open Catalog

def words : List String := ["וכן", "שמעתי", "ממנו", "שיוצאים", "בערקבלין", "בפסח:", "מאי", "ערקבלין", "אמר", "ריש", "לקיש", "אצוותא", "חרוזיאתא:"]

abbrev fulfillsMaror (bitterHerb onPassover : Bool) := bitterHerb && onPassover
abbrev isArkablin (palmFiber wrapsTree : Bool) := palmFiber && wrapsTree

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 8).take 3 = ["אמר", "ריש", "לקיש"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 5 = ["וכן", "שמעתי", "ממנו", "שיוצאים", "בערקבלין"]) ∧
    (fulfillsMaror true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 6).take 6 = ["מאי", "ערקבלין", "אמר", "ריש", "לקיש", "אצוותא"]) ∧
    (isArkablin true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ArkablinBitterHerb
