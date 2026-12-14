import VerifiedTalmud.Catalog
/-! 122a:6–7. The first flag follows Rabbi Akiva (ר״ע), the second says the hide was flayed with a knife. The Gemara concludes that for Rabbi Yishmael even a knife-flayed hide does not nullify. Rabbi Akiva, for whom the hide nullifies the flesh however it was flayed. -/
namespace Talmud.HideFlayedByKnife
open Catalog

def paragraph6 : List String := ["אלא", "אי", "אמרת", "פלטתו", "סכין", "לר'", "ישמעאל", "בטיל", "רב", "הונא", "דאמר", "כמאן"]
def paragraph7 : List String := ["אלא", "לעולם", "פלטתו", "סכין", "לר'", "ישמעאל", "לא", "בטיל", "ורב", "הונא", "דאמר", "כר\"ע"]

def words : List String := paragraph6 ++ paragraph7
abbrev nullifies (akiva byKnife : Bool) : Bool := akiva

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 6).take 1 = ["ישמעאל"]) else
  if p = «rav-huna» then decide ((words.drop 8).take 2 = ["רב", "הונא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 23).take 1 = ["כר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 4 = ["רב", "הונא", "דאמר", "כמאן"]) ∧
    (nullifies false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 18).take 5 = ["לא", "בטיל", "ורב", "הונא", "דאמר"]) ∧
    (nullifies true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.HideFlayedByKnife
