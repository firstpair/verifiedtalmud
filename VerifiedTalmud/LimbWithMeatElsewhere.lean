import VerifiedTalmud.Catalog
/-! 84b:19. The first flag selects Rabbi Yoḥanan’s view, the second says there is an olive-bulk of meat at the place broken, the third that there is one elsewhere on the limb. For him meat elsewhere suffices. With the same flags, Reish Lakish requires the olive-bulk at the place broken. -/
namespace Talmud.LimbWithMeatElsewhere
open Catalog

def words : List String := ["איתמר", "אבר", "שאין", "עליו", "כזית", "בשר", "במקום", "זה", "ויש", "עליו", "כזית", "בשר", "במקום", "אחר", "רבי", "יוחנן", "אמר", "יש", "בו", "משום", "שבירת", "העצם", "רבי", "שמעון", "בן", "לקיש", "אמר", "אין", "בו", "משום", "שבירת", "עצם"]

abbrev breakingProhibited (yochananView oliveHere oliveElsewhere : Bool) := oliveHere || (yochananView && oliveElsewhere)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 5 = ["רבי", "יוחנן", "אמר", "יש", "בו"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 22).take 5 = ["רבי", "שמעון", "בן", "לקיש", "אמר"]) else
  false

theorem textualCase (h e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 14).take 8 = ["רבי", "יוחנן", "אמר", "יש", "בו", "משום", "שבירת", "העצם"]) ∧
    (breakingProhibited true h e = true ↔ h = true ∨ e = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases e <;> decide

theorem consequence (h e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 22).take 10 = ["רבי", "שמעון", "בן", "לקיש", "אמר", "אין", "בו", "משום", "שבירת", "עצם"]) ∧
    (breakingProhibited false h e = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases e <;> decide

end Talmud.LimbWithMeatElsewhere
