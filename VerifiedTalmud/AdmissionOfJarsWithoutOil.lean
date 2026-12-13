import VerifiedTalmud.Catalog
/-! 38b:17. Admon counts the jars within the claim and Rabban Gamliel agrees. Given an admission of the jars alone, the partial-admission test turns exactly on that interpretation. In the comparison confined to admitting the containers while disputing the contents, the two readings of the claim differ only on an admission of the jars alone. -/
namespace Talmud.AdmissionOfJarsWithoutOil
open Catalog

def words : List String := ["הטוען", "לחבירו", "בכדי", "שמן", "והודה", "לו", "בקנקנים", "אדמון", "אומר", "הואיל", "והודה", "לו", "מקצת", "ממין", "הטענה", "ישבע", "וחכמים", "אומרים", "אין", "ההודאה", "ממין", "הטענה", "אמר", "רבן", "גמליאל", "רואה", "אני", "את", "דברי", "אדמון"]

def oath (includesJar concedesJar concedesOil : Bool) := includesJar && concedesJar && !concedesOil

def inPassage (p : Person) : Bool :=
  if p = «admon» then decide ((words.drop 7).take 1 = ["אדמון"]) else
  if p = «rabban-gamliel» then decide ((words.drop 23).take 2 = ["רבן", "גמליאל"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «admon» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 7 = ["הטוען", "לחבירו", "בכדי", "שמן", "והודה", "לו", "בקנקנים"] ∧
     (words.drop 9).take 7 = ["הואיל", "והודה", "לו", "מקצת", "ממין", "הטענה", "ישבע"] ∧
     (words.drop 25).take 5 = ["רואה", "אני", "את", "דברי", "אדמון"]) ∧
    (oath j true false = j) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (j o : Bool) :
    (inPassage «admon» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 4).take 3 = ["והודה", "לו", "בקנקנים"] ∧
     (words.drop 16).take 6 = ["וחכמים", "אומרים", "אין", "ההודאה", "ממין", "הטענה"]) ∧
    (oath true j o ≠ oath false j o ↔ j = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases o <;> decide

end Talmud.AdmissionOfJarsWithoutOil
