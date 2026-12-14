import VerifiedTalmud.Catalog
/-! 21b:3–4. The first flag marks a place from which the grain tithe is brought, the second Eretz Yisrael. The verse juxtaposes the firstborn with the tithe of grain. ר"ע is Rabbi Akiva. From a place where the grain tithe is not brought up, the firstborn is not brought up either. -/
namespace Talmud.FirstbornFollowsTheGrainTithe
open Catalog

def paragraph3 : List String := ["ר\"ע", "אומר", "יכול", "יעלה", "אדם", "בכור", "מחוצה", "לארץ", "לארץ", "בזמן", "שבית", "המקדש", "קיים", "ויקריבנו", "ת\"ל", "(דברים", "יד,", "כג)", "ואכלת", "לפני", "ה'", "אלהיך", "מעשר", "דגנך", "ותירושך", "ויצהרך", "ובכורות", "בקרך", "וצאנך", "ממקום", "שאתה", "מעלה", "מעשר", "דגן", "אתה", "מעלה", "בכור"]
def paragraph4 : List String := ["וממקום", "שאי", "אתה", "מעלה", "מעשר", "דגן", "אי", "אתה", "מעלה", "בכור"]

def words : List String := paragraph3 ++ paragraph4
abbrev bringsFirstborn (titheBrought fromLand : Bool) := titheBrought && fromLand

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 3 = ["ר\"ע", "אומר", "יכול"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 29).take 8 = ["ממקום", "שאתה", "מעלה", "מעשר", "דגן", "אתה", "מעלה", "בכור"]) ∧
    (bringsFirstborn true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 37).take 10 = ["וממקום", "שאי", "אתה", "מעלה", "מעשר", "דגן", "אי", "אתה", "מעלה", "בכור"]) ∧
    (bringsFirstborn false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.FirstbornFollowsTheGrainTithe
