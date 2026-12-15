import VerifiedTalmud.Catalog
/-! 72a:11–12. Codes: 0 pure, 1 contact with a carcass, 2 contact with a slaughtered tereifa. Severing first leaves the flesh pure; slaughtering first gives contact with a carcass in Rabbi Meir’s statement. They treat the limb as a slaughtered tereifa, so the flesh has that lesser contact impurity. -/
namespace Talmud.NeitherFetusLegNorItsMother
open Catalog

def paragraph11 : List String := ["מתני׳", "בהמה", "המקשה", "לילד", "והוציא", "עובר", "את", "ידו", "וחתכה", "ואח\"כ", "שחט", "את", "אמו", "הבשר", "טהור", "שחט", "את", "אמו", "ואח\"כ", "חתכה", "הבשר", "מגע", "נבלה", "דברי", "ר\"מ"]
def paragraph12 : List String := ["וחכמים", "אומרים", "מגע", "טרפה", "שחוטה"]

def words : List String := paragraph11 ++ paragraph12
abbrev status (severedFirst meirView : Bool) : Nat := if severedFirst then 0 else if meirView then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 24).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 5 = ["הבשר", "מגע", "נבלה", "דברי", "ר\"מ"]) ∧
    (status true true = 0 ∧ status false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 25).take 5 = ["וחכמים", "אומרים", "מגע", "טרפה", "שחוטה"]) ∧
    (status false false = 2 ∧ status true false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeitherFetusLegNorItsMother
