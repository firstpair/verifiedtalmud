import VerifiedTalmud.Catalog
/-! 64a:12. The flags record rest in this world and in the world to come. The saying denies rest in both worlds, so either kind of rest is excluded. -/
namespace Talmud.ScholarsWithoutRest
open Catalog

def words : List String := ["אמר", "רבי", "חייא", "בר", "אשי", "אמר", "רב", "תלמידי", "חכמים", "אין", "להם", "מנוחה", "לא", "בעולם", "הזה", "ולא", "בעולם", "הבא", "שנאמר", "ילכו", "מחיל", "אל", "חיל", "יראה", "אל", "אלהים", "בציון:"]

abbrev restless (restHere restThere : Bool) := !restHere && !restThere

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 2).take 3 = ["חייא", "בר", "אשי"]) else
  if p = «rav» then decide ((words.drop 5).take 3 = ["אמר", "רב", "תלמידי"]) else
  false

theorem textualCase (h t : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 6 = ["לא", "בעולם", "הזה", "ולא", "בעולם", "הבא"]) ∧
    (restless h t = true ↔ h = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 3 = ["אין", "להם", "מנוחה"]) ∧
    (restless true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ScholarsWithoutRest
