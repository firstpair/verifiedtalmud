import VerifiedTalmud.Catalog
/-! 98b:17–18. The first flag marks the setting by Aaron and his sons, the second lamps turned sideways. They turned them toward the middle. The number counts the lamps, the flag that they turn toward the middle. Six face the middle one, and Rabbi Natan learns that the middle is the most praised. -/
namespace Talmud.LampsFacingTheMiddleLamp
open Catalog

def paragraph17 : List String := ["אלא", "הכתיב", "יערוך", "אותו", "אהרן", "ובניו", "דמצדד", "להו", "אצדודי"]
def paragraph18 : List String := ["דתניא", "(במדבר", "ח,", "ב)", "אל", "מול", "פני", "המנורה", "יאירו", "שבעת", "הנרות", "מלמד", "שהיו", "מצדדין", "פניהם", "כלפי", "נר", "אמצעי", "אמר", "רבי", "נתן", "מכאן", "שאמצעי", "משובח"]

def words : List String := paragraph17 ++ paragraph18
abbrev ordered (byAaron turned : Bool) : Bool := byAaron && turned
abbrev facesTurned (lamps : Nat) (towardMiddle : Bool) : Nat := if towardMiddle then lamps - 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 4).take 1 = ["אהרן"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 29).take 1 = ["נתן"]) else
  false

theorem textualCase  :
    (inPassage «aaron» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 2).take 4 = ["יערוך", "אותו", "אהרן", "ובניו"]) ∧
    (ordered true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «aaron» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 13).take 7 = ["אל", "מול", "פני", "המנורה", "יאירו", "שבעת", "הנרות"]) ∧
    (facesTurned 7 true = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LampsFacingTheMiddleLamp
