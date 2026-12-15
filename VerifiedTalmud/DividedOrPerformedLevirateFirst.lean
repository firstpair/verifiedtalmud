import VerifiedTalmud.Catalog
/-! 82a:9–10. Dividing the property and then performing levirate marriage are two separate acts, modeled as 2; levirate marriage with the division following is treated as one transaction, modeled as 1. The first flag marks Reish Lakish’s ruling, the second that levirate marriage came first. For Reish Lakish the division is void in either order, and the halakha follows him; the version Rav Sheshet attacked voided it at least where levirate marriage came first. -/
namespace Talmud.DividedOrPerformedLevirateFirst
open Catalog

def paragraph9 : List String := ["מתקיף", "לה", "רב", "ששת", "השתא", "יבם", "ואח\"כ", "חילק", "לא", "עשה", "ולא", "כלום", "חילק", "ואח\"כ", "יבם", "מבעיא", "שני", "מעשים", "הוו"]
def paragraph10 : List String := ["כי", "אתא", "רבין", "אמר", "ר\"ל", "בין", "יבם", "ואח\"כ", "חילק", "בין", "חילק", "ואח\"כ", "יבם", "לא", "עשה", "ולא", "כלום", "והלכתא", "לא", "עשה", "ולא", "כלום:"]

def words : List String := paragraph9 ++ paragraph10
abbrev actsCount (dividedFirst : Bool) : Nat := if dividedFirst then 2 else 1
abbrev divisionVoid (reishLakish yibbumFirst : Bool) : Bool := reishLakish || yibbumFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 2 = ["רב", "ששת"]) else
  if p = «ravin» then decide ((words.drop 21).take 1 = ["רבין"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 23).take 1 = ["ר\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 16).take 3 = ["שני", "מעשים", "הוו"]) ∧
    (actsCount true = 2 ∧ actsCount false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 32).take 5 = ["לא", "עשה", "ולא", "כלום", "והלכתא"]) ∧
    (divisionVoid true y = true ∧ divisionVoid false true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.DividedOrPerformedLevirateFirst
