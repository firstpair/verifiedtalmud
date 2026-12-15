import VerifiedTalmud.Catalog
/-! 69b:4. The flags mark that the claim is paid from land and that it is paid from movables. Rava rules that it comes from land and not from movables. The ruling covers sustenance, the marriage contract and the dowry, one kind each. -/
namespace Talmud.LandNotMovablesFromHeirs
open Catalog

def words : List String := ["אמר", "רבא", "הלכתא", "ממקרקעי", "ולא", "ממטלטלי", "בין", "למזוני", "בין", "לכתובה", "בין", "לפרנסה:"]

abbrev collects (fromLand fromMovables : Bool) : Bool := fromLand && !fromMovables
abbrev claims (food ketubba dowry : Nat) : Nat := food + ketubba + dowry

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (l m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 4 = ["הלכתא", "ממקרקעי", "ולא", "ממטלטלי"]) ∧
    (collects l m = true → l = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases m <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 6).take 6 = ["בין", "למזוני", "בין", "לכתובה", "בין", "לפרנסה:"]) ∧
    (claims 1 1 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LandNotMovablesFromHeirs
