import VerifiedTalmud.Catalog
/-! 4b:1. The fragment completes the exemption on the previous page. Walking requires shoes in this case and entry requires bare feet. The exposition of Isaiah treats entering with shoes as trampling the courts. Other grounds for exemption are outside this test. -/
namespace Talmud.TheBarefootApproachToTheCourts
open Catalog

def words : List String := ["מפנקי", "דכתיב", "(ישעיהו", "א,", "יב)", "כי", "תבאו", "לראות", "פני", "מי", "בקש", "זאת", "מידכם", "רמוס", "חצרי"]

abbrev entry573 (needsShoes wearing : Bool) := (!needsShoes || wearing) && !wearing

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 2).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 0).take 1 = ["מפנקי"]) ∧
    (entry573 true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (n w : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 9).take 6 = ["מי", "בקש", "זאת", "מידכם", "רמוס", "חצרי"]) ∧
    (entry573 n w = true ↔ n = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases w <;> decide

end Talmud.TheBarefootApproachToTheCourts
