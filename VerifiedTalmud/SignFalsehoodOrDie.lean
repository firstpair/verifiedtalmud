import VerifiedTalmud.Catalog
/-! 19a:1–2. Witnesses sign only when the act was done by an adult. A signed deed of a minor is the excluded case. Rav Ḥisda explains that they should have died first. Their plea therefore incriminates them. -/
namespace Talmud.SignFalsehoodOrDie
open Catalog

def paragraph1 : List String := ["חזקה", "אין", "העדים", "חותמין", "על", "השטר", "אא\"כ", "נעשה", "בגדול", "אלא", "אנוסין", "מ\"ט"]
def paragraph2 : List String := ["אמר", "רב", "חסדא", "קסבר", "ר\"מ", "עדים", "שאמרו", "להם", "חתמו", "שקר", "ואל", "תהרגו", "יהרגו", "ואל", "יחתמו", "שקר"]

def words : List String := paragraph1 ++ paragraph2
abbrev presumed (signed adult : Bool) := !signed || adult
abbrev believed (claimsCoercion mustDieFirst : Bool) := claimsCoercion && !mustDieFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 12).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbi-meir» then decide ((words.drop 15).take 2 = ["קסבר", "ר\"מ"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 9 = ["חזקה", "אין", "העדים", "חותמין", "על", "השטר", "אא\"כ", "נעשה", "בגדול"]) ∧
    (presumed s a = false ↔ s = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence (c m : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 8 = ["חתמו", "שקר", "ואל", "תהרגו", "יהרגו", "ואל", "יחתמו", "שקר"]) ∧
    (believed c m = true ↔ c = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

end Talmud.SignFalsehoodOrDie
