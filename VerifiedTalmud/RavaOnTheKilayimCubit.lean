import VerifiedTalmud.Catalog
/-! 4a:6–7. The flags mark that the cubit is one for diverse kinds and that one measures it exactly or short. Rava reads Rabban Shimon ben Gamliel (taken to be Rabban Shimon ben Gamliel II) as forbidding such exact measurement of the kilayim cubit. The objection proposes it excludes the cubit of a sukka and the cubit of an alleyway: two cubits, one each. -/
namespace Talmud.RavaOnTheKilayimCubit
open Catalog

def paragraph6 : List String := ["אמר", "לך", "רבא", "רשב\"ג", "הא", "אתא", "לאשמועינן", "אמת", "כלאים", "לא", "יצמצם"]
def paragraph7 : List String := ["ולימא", "אמת", "כלאים", "לא", "יצמצם", "באמה", "בת", "ששה", "למעוטי", "מאי", "לאו", "למעוטי", "אמת", "סוכה", "ואמת", "מבוי"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayMeasureExactly (kilayimCubit reduces : Bool) : Bool := !(kilayimCubit && reduces)
abbrev excludedCubits (sukka alley : Nat) : Nat := sukka + alley

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 3).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (k r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 4 = ["אמת", "כלאים", "לא", "יצמצם"]) ∧
    (mayMeasureExactly k r = false ↔ k = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases r <;> decide

theorem consequence (s a : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 19).take 8 = ["למעוטי", "מאי", "לאו", "למעוטי", "אמת", "סוכה", "ואמת", "מבוי"]) ∧
    (s = 1 → a = 1 → excludedCubits s a = 2) := by
  refine ⟨by decide, ?_⟩
  unfold excludedCubits
  omega

end Talmud.RavaOnTheKilayimCubit
