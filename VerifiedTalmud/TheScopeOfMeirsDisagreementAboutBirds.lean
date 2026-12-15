import VerifiedTalmud.Catalog
/-! 23a:17. Other denotes the additional bird species in the inference. Compare with a reading limited to the previously discussed group. Track the proposed scope of Meir’s disagreement only. -/
namespace Talmud.TheScopeOfMeirsDisagreementAboutBirds
open Catalog

def words : List String := ["אלא", "פשיטא", "בשאר", "עופות", "מכלל", "דר\"מ", "פליג", "בשאר", "עופות"]

abbrev includes (extended other : Bool) := extended || !other
abbrev dissent := «rabbi-meir»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 5).take 1 = ["דר\"מ"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 4 = ["אלא", "פשיטא", "בשאר", "עופות"] ∧
     (words.drop 4).take 5 = ["מכלל", "דר\"מ", "פליג", "בשאר", "עופות"]) ∧
    (dissent = «rabbi-meir» ∧ (includes true o ≠ includes false o ↔ o = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 5 = ["מכלל", "דר\"מ", "פליג", "בשאר", "עופות"]) ∧
    (includes e true = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheScopeOfMeirsDisagreementAboutBirds
