import VerifiedTalmud.Catalog
/-! 19b:1–2. The flag says whose view; invalid. Valid. -/
namespace Talmud.HutWithoutRoof
open Catalog

def paragraph1 : List String := ["טיט", "הנרוק", "יוכיח", "שמצטרף", "לארבעים", "סאה", "והטובל", "בו", "לא", "עלתה", "לו", "טבילה:"]
def paragraph2 : List String := ["מתני׳", "העושה", "סוכתו", "כמין", "צריף", "או", "שסמכה", "לכותל", "ר'", "אליעזר", "פוסל", "מפני", "שאין", "לה", "גג", "וחכמים", "מכשירין:"]

def words : List String := paragraph1 ++ paragraph2
abbrev valid4318 (eliezer : Bool) : Bool := !eliezer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 20).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 7 = ["ר'", "אליעזר", "פוסל", "מפני", "שאין", "לה", "גג"]) ∧
    (valid4318 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 27).take 2 = ["וחכמים", "מכשירין:"]) ∧
    (valid4318 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HutWithoutRoof
