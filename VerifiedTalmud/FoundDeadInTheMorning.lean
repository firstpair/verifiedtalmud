import VerifiedTalmud.Catalog
/-! 4a:7–8. The first flag marks the Rabbis’ view, the second that the person was found dead. Rabbi Meir (written ר"מ, the project convention) deems the one who touched him pure, whatever was found. The Rabbis deem him impure, because all impurities are presumed to be as they were when found: dead in the morning, so dead at night. -/
namespace Talmud.FoundDeadInTheMorning
open Catalog

def paragraph7 : List String := ["ומי", "מחזקינן", "והתנן", "נגע", "באחד", "בלילה", "ואינו", "יודע", "אם", "חי", "אם", "מת", "ולמחר", "השכים", "ומצאו", "מת", "ר\"מ", "מטהר"]
def paragraph8 : List String := ["וחכמים", "מטמאין", "שכל", "הטמאות", "כשעת", "מציאתן"]

def words : List String := paragraph7 ++ paragraph8
abbrev impure (rabbisView foundDead : Bool) : Bool := rabbisView && foundDead

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 16).take 2 = ["ר\"מ", "מטהר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 16).take 2 = ["ר\"מ", "מטהר"]) ∧
    (impure false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 4 = ["שכל", "הטמאות", "כשעת", "מציאתן"]) ∧
    (impure true true = true ∧ impure true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoundDeadInTheMorning
