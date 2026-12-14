import VerifiedTalmud.Catalog
/-! 15b:4–6. The model follows Rabbi Abba’s clarification that Rabbi Yoḥanan spoke of doubt. They differ exactly when one is certain and the other doubtful. -/
namespace Talmud.FixedCycleReckoning
open Catalog

def paragraph4 : List String := ["אמר", "רב", "שמואל", "משמיה", "דרבי", "יוחנן", "אשה", "שיש", "לה", "וסת", "בעלה", "מחשב", "ימי", "וסתה", "ובא", "עליה"]
def paragraph5 : List String := ["אמר", "ליה", "רב", "שמואל", "בר", "ייבא", "לרבי", "אבא", "אמר", "רבי", "יוחנן", "אפילו", "ילדה", "דבזיזא", "למטבל"]
def paragraph6 : List String := ["אמר", "ליה", "אטו", "ודאי", "ראתה", "מי", "אמר", "רבי", "יוחנן", "אימר", "דאמר", "רבי", "יוחנן", "ספק", "ראתה", "ספק", "לא", "ראתה", "ואם", "תמצא", "לומר", "ראתה", "אימא", "טבלה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev permitted (certainlySaw : Bool) := !certainlySaw

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  if p = «rabbi-abba» then decide ((words.drop 22).take 2 = ["לרבי", "אבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 6).take 10 = ["אשה", "שיש", "לה", "וסת", "בעלה", "מחשב", "ימי", "וסתה", "ובא", "עליה"]) ∧
    (permitted s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 44).take 5 = ["ספק", "ראתה", "ספק", "לא", "ראתה"]) ∧
    (permitted a ≠ permitted b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FixedCycleReckoning
