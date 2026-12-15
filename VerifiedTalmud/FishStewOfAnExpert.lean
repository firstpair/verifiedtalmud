import VerifiedTalmud.Catalog
/-! 34b:2–3. The flags mark that an expert prepared it and that it is ḥilak. Fish stew of an expert is permitted; Rabbi Yehuda ben Gamliel, citing Rabbi Ḥanina ben Gamliel, permits ḥilak of an expert too. Avimi son of Rabbi Abbahu explains that the first and second batches are fatty and need no wine, so they are permitted; from the third on wine is added. So the first two batches are permitted and the third is not. -/
namespace Talmud.FishStewOfAnExpert
open Catalog

def paragraph2 : List String := ["והמורייס:", "ת\"ר", "מורייס", "אומן", "מותר", "ר'", "יהודה", "בן", "גמליאל", "אומר", "משום", "ר'", "חנינא", "ב\"ג", "אף", "חילק", "אומן", "מותר"]
def paragraph3 : List String := ["תני", "אבימי", "בריה", "דר'", "אבהו", "מורייס", "אומן", "מותר", "הוא", "תני", "לה", "והוא", "א\"ל", "פעם", "ראשון", "ושני", "מותר", "שלישי", "אסור", "מ\"ט", "פעם", "ראשון", "ושני", "דנפיש", "שומנייהו", "לא", "צריך", "למירמי", "בהו", "חמרא", "מכאן", "ואילך", "רמו", "בהו", "חמרא"]

def words : List String := paragraph2 ++ paragraph3
abbrev permittedBatch (batch : Nat) : Bool := decide (batch ≤ 2)
abbrev expertPermitted (p : Person) (expert hilak : Bool) : Bool := expert && (!hilak || decide (p = «rebbi-jehudah-b-gamliel»))

def inPassage (p : Person) : Bool :=
  if p = «rebbi-jehudah-b-gamliel» then decide ((words.drop 5).take 4 = ["ר'", "יהודה", "בן", "גמליאל"]) else
  if p = «avimi-b-abbahu» then decide ((words.drop 19).take 1 = ["אבימי"]) else
  false

theorem textualCase (e h : Bool) :
    (inPassage «rebbi-jehudah-b-gamliel» = true ∧
     inPassage «avimi-b-abbahu» = true ∧
     (words.drop 5).take 13 = ["ר'", "יהודה", "בן", "גמליאל", "אומר", "משום", "ר'", "חנינא", "ב\"ג", "אף", "חילק", "אומן", "מותר"]) ∧
    (expertPermitted «rebbi-jehudah-b-gamliel» e h = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases h <;> decide

theorem consequence  :
    (inPassage «rebbi-jehudah-b-gamliel» = true ∧
     inPassage «avimi-b-abbahu» = true ∧
     (words.drop 31).take 6 = ["פעם", "ראשון", "ושני", "מותר", "שלישי", "אסור"]) ∧
    (permittedBatch 1 = true ∧ permittedBatch 2 = true ∧ permittedBatch 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FishStewOfAnExpert
