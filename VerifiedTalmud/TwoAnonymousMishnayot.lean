import VerifiedTalmud.Catalog
/-! 4a:4–5. The second flag marks his earlier view. The earlier ruling was not removed when the later one was taught. -/
namespace Talmud.TwoAnonymousMishnayot
open Catalog

def paragraph4 : List String := ["ולטעמיך", "רבי", "גופיה", "היכי", "סתם", "לן", "הכא", "הכי", "והכא", "הכי"]
def paragraph5 : List String := ["אלא", "מעיקרא", "סבר", "לאו", "שאין", "בו", "מעשה", "לוקין", "עליו", "וסתמה", "והדר", "סבר", "אין", "לוקין", "עליו", "וסתמה", "ומשנה", "לא", "זזה", "ממקומה"]

def words : List String := paragraph4 ++ paragraph5
abbrev lashes (noAction earlyView : Bool) := !noAction || earlyView

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 2 = ["רבי", "גופיה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 13).take 6 = ["לאו", "שאין", "בו", "מעשה", "לוקין", "עליו"]) ∧
    (lashes true e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (early late : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 26).take 4 = ["ומשנה", "לא", "זזה", "ממקומה"]) ∧
    (early = 1 → late = 1 → early + late = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoAnonymousMishnayot
