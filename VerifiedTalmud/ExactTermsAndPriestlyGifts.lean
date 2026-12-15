import VerifiedTalmud.Catalog
/-! 45b:20–21. Model the priority for identical terms among otherwise admissible sources. The candidate has matching wording. The additional test excludes the burnt offerings described here. -/
namespace Talmud.ExactTermsAndPriestlyGifts
open Catalog

def paragraph20 : List String := ["ה\"מ", "היכא", "דליכא", "דדמי", "ליה", "אבל", "היכא", "דאיכא", "דדמי", "ליה", "מדדמי", "ליה", "ילפינן"]
def paragraph21 : List String := ["ור\"ע", "נמי", "לילף", "יהיו", "מיהיו", "דנין", "דבר", "שמתנה", "לכהן", "מדבר", "שמתנה", "לכהן", "לאפוקי", "הני", "דעולות", "נינהו"]

def words : List String := paragraph20 ++ paragraph21
abbrev preferred (exactAvailable exact : Bool) := !exactAvailable || exact
abbrev comparable (gift : Bool) := gift
abbrev teacher := «rabbi-akiva»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 13).take 1 = ["ור\"ע"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 5 = ["ה\"מ", "היכא", "דליכא", "דדמי", "ליה"] ∧
     (words.drop 5).take 8 = ["אבל", "היכא", "דאיכא", "דדמי", "ליה", "מדדמי", "ליה", "ילפינן"]) ∧
    (preferred a false = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 5 = ["ור\"ע", "נמי", "לילף", "יהיו", "מיהיו"] ∧
     (words.drop 18).take 7 = ["דנין", "דבר", "שמתנה", "לכהן", "מדבר", "שמתנה", "לכהן"]) ∧
    (teacher = «rabbi-akiva» ∧ (preferred true true ≠ comparable g ↔ g = false)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ExactTermsAndPriestlyGifts
