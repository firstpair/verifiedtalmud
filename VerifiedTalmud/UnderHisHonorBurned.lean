import VerifiedTalmud.Catalog
/-! 113b:12–13. The flags mark what is under his honor and the actual body. Rabbi Yoḥanan, who called his clothes “my honor”, reads it as their garments. The flags mark the soul burned and a burning like that of Aaron’s sons. As with them, the soul burned and the body remained. Rabbi Elazar, abbreviated ר"א in the paragraph, is not linked. -/
namespace Talmud.UnderHisHonorBurned
open Catalog

def paragraph12 : List String := ["(ישעיהו", "י,", "טז)", "ותחת", "כבודו", "יקד", "יקוד", "כיקוד", "אש", "א\"ר", "יוחנן", "ותחת", "כבודו", "ולא", "כבודו", "ממש", "ר'", "יוחנן", "לטעמיה", "דר'", "יוחנן", "קרי", "למאניה", "מכבדותי"]
def paragraph13 : List String := ["ר\"א", "אומר", "ותחת", "כבודו", "תחת", "כבודו", "ממש", "ר'", "שמואל", "בר", "נחמני", "אמר", "תחת", "כבודו", "כשריפת", "בני", "אהרן", "מה", "להלן", "שריפת", "נשמה", "וגוף", "קיים", "אף", "כאן", "שריפת", "נשמה", "וגוף", "קיים"]

def words : List String := paragraph12 ++ paragraph13
abbrev clothesBurned (underHonor actualBody : Bool) := underHonor && !actualBody
abbrev bodyRemains (soulBurned likeSonsOfAaron : Bool) := !soulBurned || likeSonsOfAaron

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["יוחנן", "ותחת"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 32).take 3 = ["שמואל", "בר", "נחמני"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 11).take 5 = ["ותחת", "כבודו", "ולא", "כבודו", "ממש"]) ∧
    (clothesBurned true false = true ∧ clothesBurned u true = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 38).take 3 = ["כשריפת", "בני", "אהרן"]) ∧
    (bodyRemains true true = true ∧ bodyRemains false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.UnderHisHonorBurned
