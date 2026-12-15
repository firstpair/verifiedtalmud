import VerifiedTalmud.Catalog
/-! 3b:13–15. The flag marks Rabbi’s view. The Rabbis accept a sukka holding his head, most of his body and his table, seven handbreadths; Rabbi requires four cubits, twenty-four handbreadths. The cubit of diverse kinds is six handbreadths, so four cubits of the bald patch of the vineyard are twenty-four. -/
namespace Talmud.CubitsOfSixHandbreadths
open Catalog

def paragraph13 : List String := ["כרבנן", "דאמרי", "אפי'", "אינה", "מחזקת", "אלא", "ראשו", "ורובו", "ושולחנו"]
def paragraph14 : List String := ["ואיבעית", "אימא", "לעולם", "רבי", "היא", "ורוב", "אמות", "קאמר"]
def paragraph15 : List String := ["אמת", "כלאים", "באמה", "בת", "ששה", "למאי", "הילכתא", "לקרחת", "הכרם", "ולמחול", "הכרם"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev minSide (rabbiView : Bool) : Nat := if rabbiView then 4 * 6 else 7
abbrev handbreadths (cubits : Nat) : Nat := 6 * cubits

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 12).take 2 = ["רבי", "היא"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 2).take 7 = ["אפי'", "אינה", "מחזקת", "אלא", "ראשו", "ורובו", "ושולחנו"]) ∧
    (minSide false = 7 ∧ minSide true = 24) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 17).take 5 = ["אמת", "כלאים", "באמה", "בת", "ששה"]) ∧
    (handbreadths 4 = 24 ∧ handbreadths 4 = minSide true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CubitsOfSixHandbreadths
