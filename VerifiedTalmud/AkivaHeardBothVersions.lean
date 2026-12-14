import VerifiedTalmud.Catalog
/-! 83b:2–3. If he held “except” he would object only to “except”, and if “on condition” only to that; one version gives one refutation. He heard that some report the case as “except” and some as “on condition”, and answered each version with its own refutation. -/
namespace Talmud.AkivaHeardBothVersions
open Catalog

def paragraph2 : List String := ["ור\"ע", "אי", "חוץ", "סבירא", "ליה", "לותיב", "חוץ", "ואי", "על", "מנת", "ס\"ל", "לותיב", "על", "מנת"]
def paragraph3 : List String := ["ר\"ע", "שמיע", "ליה", "דאיכא", "דאמר", "חוץ", "ואיכא", "דאמר", "על", "מנת", "מ\"ד", "חוץ", "האי", "פירכא", "ומ\"ד", "על", "מנת", "האי", "פירכא"]

def words : List String := paragraph2 ++ paragraph3
abbrev refutations (heardExcept heardCondition : Bool) : Nat := (if heardExcept then 1 else 0) + (if heardCondition then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 2 = ["ור\"ע", "אי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 6 = ["אי", "חוץ", "סבירא", "ליה", "לותיב", "חוץ"]) ∧
    (refutations true false = 1 ∧ refutations false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 17).take 7 = ["דאיכא", "דאמר", "חוץ", "ואיכא", "דאמר", "על", "מנת"]) ∧
    (refutations true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaHeardBothVersions
