import VerifiedTalmud.Catalog
/-! 42a:3–4. The first flag marks a woman hurt by men struggling, the second one hurt by an ox. Rabbi Yosei HaGelili reads it as clear of payment for the offspring. The flags are as before. The verse on miscarriage already says “men”, not oxen. -/
namespace Talmud.MenAndNotOxenForMiscarriage
open Catalog

def paragraph3 : List String := ["תניא", "אידך", "(שמות", "כא,", "כח)", "בעל", "השור", "נקי", "רבי", "יוסי", "הגלילי", "אומר", "נקי", "מדמי", "ולדות"]
def paragraph4 : List String := ["אמר", "לו", "ר\"ע", "הרי", "הוא", "אומר", "(שמות", "כא,", "כב)", "כי", "ינצו", "אנשים", "(ונגפו", "אשה)", "אנשים", "ולא", "שוורים"]

def words : List String := paragraph3 ++ paragraph4
abbrev paysForFetus (struckByMen struckByOx : Bool) : Bool := struckByMen && !struckByOx

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 8).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 15).take 3 = ["אמר", "לו", "ר\"ע"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 3 = ["נקי", "מדמי", "ולדות"]) ∧
    (paysForFetus m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 29).take 3 = ["אנשים", "ולא", "שוורים"]) ∧
    (paysForFetus true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MenAndNotOxenForMiscarriage
