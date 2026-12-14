import VerifiedTalmud.Catalog
/-! 40b:11. The flag selects one of the two cases under discussion. A true flag means coming near the vineyard. -/
namespace Talmud.AroundTheVineyard
open Catalog

def words : List String := ["עולא", "אמר", "אחד", "זה", "ואחד", "זה", "אסור", "משום", "לך", "לך", "אמרינן", "נזירא", "סחור", "סחור", "לכרמא", "לא", "תקרב"]

abbrev permitted (_first : Bool) := false
abbrev safe (near : Bool) := !near

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 1 = ["עולא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 2).take 5 = ["אחד", "זה", "ואחד", "זה", "אסור"]) ∧
    (permitted a = permitted b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (n : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 11).take 6 = ["נזירא", "סחור", "סחור", "לכרמא", "לא", "תקרב"]) ∧
    (safe n = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.AroundTheVineyard
