import VerifiedTalmud.Catalog
/-! 67a:5. Restrict the school of Rabbi Yishmael’s interpretation to the listed waters and fish lacking the required signs. Removal from the scope of this prohibition is the permission modeled here. -/
namespace Talmud.WatersIncludedAndExcludedByAmplification
open Catalog

def words : List String := ["דבי", "ר'", "ישמעאל", "תנא", "במים", "במים", "שתי", "פעמים", "אין", "זה", "כלל", "ופרט", "אלא", "ריבה", "ומיעט", "במים", "ריבה", "בימים", "ובנחלים", "מיעט", "במים", "חזר", "וריבה", "ריבה", "ומיעט", "וריבה", "ריבה", "הכל", "מאי", "רבי", "חריצין", "ונעיצין", "לאיסורא", "ומאי", "מיעט", "בורות", "שיחין", "ומערות", "להתירא"]

inductive Water where | trench | channel | pit | ditch | cave deriving DecidableEq
abbrev excluded (w : Water) := w ∈ [Water.pit, .ditch, .cave]
abbrev prohibited (w : Water) := ¬ excluded w

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase (w : Water) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 20).take 3 = ["במים", "חזר", "וריבה"] ∧
     (words.drop 28).take 5 = ["מאי", "רבי", "חריצין", "ונעיצין", "לאיסורא"]) ∧
    (prohibited w ↔ w = .trench ∨ w = .channel) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 33).take 6 = ["ומאי", "מיעט", "בורות", "שיחין", "ומערות", "להתירא"]) ∧
    (¬ prohibited .pit ∧ ¬ prohibited .ditch ∧ ¬ prohibited .cave) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WatersIncludedAndExcludedByAmplification
