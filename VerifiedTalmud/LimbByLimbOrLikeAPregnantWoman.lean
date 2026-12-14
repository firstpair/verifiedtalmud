import VerifiedTalmud.Catalog
/-! 53a:2–3. Each flag records whether that Sage reads the verb with an alef. One reads it with an ayin and the other with an alef, so exactly one of them reads alef. The first flag selects the alef reading, the second and third record the image of adding limb by limb and that of a pregnant woman. The alef reading means limb by limb; the ayin reading means swelling like a pregnant woman. -/
namespace Talmud.LimbByLimbOrLikeAPregnantWoman
open Catalog

def paragraph2 : List String := ["גמ׳", "רב", "ושמואל", "חד", "תני", "מעברין", "וחד", "תני", "מאברין"]
def paragraph3 : List String := ["מאן", "דתני", "מאברין", "אבר", "אבר", "ומאן", "דתני", "מעברין", "כאשה", "עוברה", "(בראשית", "כג,", "ט)"]

def words : List String := paragraph2 ++ paragraph3
abbrev disagree (rav shmuel : Bool) := rav != shmuel
abbrev sense (alef limb pregnant : Bool) := if alef then limb else pregnant

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 4 = ["רב", "ושמואל", "חד", "תני"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 4 = ["רב", "ושמואל", "חד", "תני"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 6 = ["חד", "תני", "מעברין", "וחד", "תני", "מאברין"]) ∧
    (disagree r s = true ↔ (r = true ∧ s = false) ∨ (r = false ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (l p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 5 = ["מאן", "דתני", "מאברין", "אבר", "אבר"]) ∧
    (sense true l p = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> decide

end Talmud.LimbByLimbOrLikeAPregnantWoman
