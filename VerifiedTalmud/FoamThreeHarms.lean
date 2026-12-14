import VerifiedTalmud.Catalog
/-! 105b:11. The flags record drinking the foam, blowing on it and pushing it aside. Each is assigned its own harm. Sinking is none of the three acts. The model records only the harms the paragraph names. -/
namespace Talmud.FoamThreeHarms
open Catalog

def words : List String := ["ואמר", "אביי", "מריש", "הוה", "אמינא", "האי", "דלא", "שתי", "אופיא", "משום", "מאיסותא", "אמר", "לי", "מר", "משום", "דקשי", "לכרסם", "מישתיה", "קשה", "לכרסם", "מינפח", "ביה", "קשיא", "לרישא", "מדחייה", "קשיא", "לעניותא", "מאי", "תקנתיה", "לשקעיה", "שקועי"]

abbrev harmful (drink blow push : Bool) := drink || blow || push

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (d b p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 17).take 10 = ["מישתיה", "קשה", "לכרסם", "מינפח", "ביה", "קשיא", "לרישא", "מדחייה", "קשיא", "לעניותא"]) ∧
    (harmful d b p = false ↔ d = false ∧ b = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases b <;> cases p <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 27).take 4 = ["מאי", "תקנתיה", "לשקעיה", "שקועי"]) ∧
    (harmful false false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoamThreeHarms
