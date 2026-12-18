import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 161b:3. Four identified signers and the fifth mark. Leave the final patronymic in its printed form. -/
namespace Talmud.SignatureMarks
open Catalog

def words : List String := ["ודלמא", "סימנא", "בעלמא", "הוא", "דשוויה", "דהא", "רב", "צייר", "כוורא", "ר'", "חנינא", "צייר", "חרותא", "רב", "חסדא", "סמ\"ך", "רב", "הושעיא", "עי\"ן", "רבא", "בר", "רב", "הונא", "מכותא", "לא", "חציף", "אינש", "לשוויה", "לשמיה", "דאבוה", "סימנא"]

def known := [(«rav»,words[8]!),(«rabbi-chanina-b-chama»,words[12]!),(«rav-chisda»,words[15]!),(«rav-hoshaya»,words[18]!)]
def signs := known.map Prod.snd ++ [words[23]!]

def participant (p : Person) : Bool :=
  if p = «rava-b-rav-huna» then decide ((words.drop 19).take 5 = ["רבא", "בר", "רב", "הונא", "מכותא"]) else
  false

theorem read : (participant «rava-b-rav-huna» = true) ∧
    (known = [(«rav»,"כוורא"),(«rabbi-chanina-b-chama»,"חרותא"),(«rav-chisda»,"סמ\"ך"),(«rav-hoshaya»,"עי\"ן")]) := by
  refine ⟨by decide, ?_⟩
  decide
theorem allFive : (participant «rava-b-rav-huna» = true) ∧
    (signs.length = 5 ∧ signs.Nodup ∧ signs.getLast? = some "מכותא" ∧
    (words.drop 19).take 4 = ["רבא","בר","רב","הונא"]) := by
  refine ⟨by decide, ?_⟩
  decide
theorem unique (p q : Person) (s : String) (h : (p,s) ∈ known) (k : (q,s) ∈ known) : (participant «rava-b-rav-huna» = true) ∧
    (p = q) := by
  refine ⟨by decide, ?_⟩
  rw [read.2] at h k
  simp at h k
  grind
theorem fish (p : Person) : (participant «rava-b-rav-huna» = true) ∧
    ((p,"כוורא") ∈ known ↔ p = «rav») := by
  refine ⟨by decide, ?_⟩
  rw [read.2]; simp

end Talmud.SignatureMarks
