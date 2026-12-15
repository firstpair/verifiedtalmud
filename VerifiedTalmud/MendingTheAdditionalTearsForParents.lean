import VerifiedTalmud.Catalog
/-! 24a:13–14. Compare Bar Kappara and the father of Rav Oshaya on the extra tears for parents. Allow either assignment of the permissive ruling. Use the two opposite assignments as witnesses to underdetermination in this paragraph. -/
namespace Talmud.MendingTheAdditionalTearsForParents
open Catalog

def paragraph13 : List String := ["כי", "תניא", "ההיא", "בכבוד", "אביו", "ואמו"]
def paragraph14 : List String := ["אותן", "קרעין", "מתאחין", "או", "אין", "מתאחין", "פליגי", "בה", "אבוה", "דרב", "אושעיא", "ובר", "קפרא", "חד", "אמר", "אין", "מתאחין", "וחד", "אמר", "מתאחין"]

def words : List String := paragraph13 ++ paragraph14
abbrev participant := «bar-kappara»
abbrev mayMend (barKappara permitsKappara : Bool) := if barKappara then permitsKappara else !permitsKappara

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 17).take 2 = ["ובר", "קפרא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «bar-kappara» = true ∧
     (words.drop 3).take 3 = ["בכבוד", "אביו", "ואמו"] ∧
     (words.drop 14).take 12 = ["אבוה", "דרב", "אושעיא", "ובר", "קפרא", "חד", "אמר", "אין", "מתאחין", "וחד", "אמר", "מתאחין"]) ∧
    (participant = «bar-kappara» ∧ mayMend true p ≠ mayMend false p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (b : Bool) :
    (inPassage «bar-kappara» = true ∧
     (words.drop 6).take 6 = ["אותן", "קרעין", "מתאחין", "או", "אין", "מתאחין"] ∧
     (words.drop 19).take 7 = ["חד", "אמר", "אין", "מתאחין", "וחד", "אמר", "מתאחין"]) ∧
    (mayMend b true ≠ mayMend b false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MendingTheAdditionalTearsForParents
