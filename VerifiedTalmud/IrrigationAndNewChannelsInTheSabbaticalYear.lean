import VerifiedTalmud.Catalog
/-! 2a:1–2. The first flag says the field depends on irrigation, the second that the water is collected rainwater. The mishna permits irrigating such a field but not from rainwater. The first flag says the time is the Sabbatical Year (not the festival week), the second that Rabbi Elazar ben Azarya’s view is followed. He forbids a new channel in both; the Sages permit it in the Sabbatical Year only. -/
namespace Talmud.IrrigationAndNewChannelsInTheSabbaticalYear
open Catalog

def paragraph1 : List String := ["מתני׳", "משקין", "בית", "השלחין", "במועד", "ובשביעית", "בין", "ממעיין", "שיצא", "בתחילה", "בין", "ממעיין", "שלא", "יצא", "בתחילה", "אבל", "אין", "משקין", "לא", "ממי", "הגשמים", "ולא", "ממי", "הקילון"]
def paragraph2 : List String := ["ואין", "עושין", "עוגיות", "לגפנים", "ר'", "אלעזר", "בן", "עזריה", "אומר", "אין", "עושין", "את", "האמה", "בתחילה", "במועד", "ובשביעית", "וחכמים", "אומרים", "עושין", "את", "האמה", "בתחילה", "בשביעית", "ומתקנין", "את", "המקולקלות", "במועד"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayIrrigate (irrigatedField rainwater : Bool) : Bool := irrigatedField && !rainwater
abbrev mayDigChannel (sabbatical eleazarView : Bool) : Bool := sabbatical && !eleazarView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 28).take 4 = ["ר'", "אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 15).take 6 = ["אבל", "אין", "משקין", "לא", "ממי", "הגשמים"]) ∧
    (mayIrrigate true false = true ∧ mayIrrigate true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 40).take 7 = ["וחכמים", "אומרים", "עושין", "את", "האמה", "בתחילה", "בשביעית"]) ∧
    (mayDigChannel true false = true ∧ mayDigChannel s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.IrrigationAndNewChannelsInTheSabbaticalYear
