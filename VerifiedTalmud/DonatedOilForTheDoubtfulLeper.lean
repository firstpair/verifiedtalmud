import VerifiedTalmud.Catalog
/-! 77a:3–4. First flag: it is redeemed inside the walls; second: it becomes non-sacred of its own accord. Inside it becomes non-sacred by itself, so nothing non-sacred is brought into the courtyard. First flag: Rabbi Shimon’s view (shimon-bar-yochai); second: the oil is the person’s remedy. The remedy of a person is different. -/
namespace Talmud.DonatedOilForTheDoubtfulLeper
open Catalog

def paragraph3 : List String := ["דפריק", "ליה", "היכא", "אי", "גוואי", "קא", "מעייל", "חולין", "לעזרה", "אי", "אבראי", "איפסיל", "ליה", "ביוצא", "לעולם", "גוואי", "וחולין", "ממילא", "הויין"]
def paragraph4 : List String := ["והא", "אמר", "רבי", "שמעון", "אין", "מתנדבין", "שמן", "תקוני", "גברא", "שאני"]

def words : List String := paragraph3 ++ paragraph4
abbrev redeemInside (inside : Bool) (nonSacredAutomatically : Bool) : Bool := inside && nonSacredAutomatically
abbrev mayDonateOil (shimonView personRemedy : Bool) : Bool := !shimonView || personRemedy

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 21).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 5 = ["לעולם", "גוואי", "וחולין", "ממילא", "הויין"]) ∧
    (redeemInside true true = true ∧ redeemInside false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 26).take 3 = ["תקוני", "גברא", "שאני"]) ∧
    (mayDonateOil true true = true ∧ mayDonateOil true false = false ∧ mayDonateOil false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DonatedOilForTheDoubtfulLeper
