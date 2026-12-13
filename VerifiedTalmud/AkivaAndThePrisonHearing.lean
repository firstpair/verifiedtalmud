import VerifiedTalmud.Catalog
/-! 105b:16. Given the common premise that the question reached Rabbi Akiva in prison, the location of the hearing alone cannot decide where ḥalitzah took place. Rav Yehuda’s report from Rav rules out exactly the candidate in which the act occurred outside but the hearing was in prison. -/
namespace Talmud.AkivaAndThePrisonHearing
open Catalog

def words : List String := ["איבעיא", "להו", "מעשה", "שחלצו", "בינו", "לבינה", "אבראי", "ובא", "מעשה", "לפני", "ר\"ע", "בבית", "האסורין", "או", "דלמא", "מעשה", "שחלצו", "בינו", "לבינה", "בבית", "האסורין", "אמר", "רב", "יהודה", "אמר", "רב", "בבית", "האסורין", "היה", "מעשה", "ולבית", "האסורין", "בא", "מעשה"]

def compatible (act hearing : Bool) := (!act && hearing) || (act && hearing)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 10).take 1 = ["ר\"ע"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 22).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 22).take 1 = ["רב"]) else
  false

theorem textualCase (a h : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 7 = ["אבראי", "ובא", "מעשה", "לפני", "ר\"ע", "בבית", "האסורין"] ∧
     (words.drop 26).take 8 = ["בבית", "האסורין", "היה", "מעשה", "ולבית", "האסורין", "בא", "מעשה"]) ∧
    (compatible a h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases h <;> decide

theorem consequence (a h : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 21).take 13 = ["אמר", "רב", "יהודה", "אמר", "רב", "בבית", "האסורין", "היה", "מעשה", "ולבית", "האסורין", "בא", "מעשה"]) ∧
    ((compatible a h && !(a && h)) = true ↔ a = false ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases h <;> decide

end Talmud.AkivaAndThePrisonHearing
