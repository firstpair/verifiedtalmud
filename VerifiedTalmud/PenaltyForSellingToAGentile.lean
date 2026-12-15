import VerifiedTalmud.Catalog
/-! 3a:7–8. The number is the slave’s value, the flag a sale to a gentile. Rabbi Yehoshua ben Levi fines him up to ten times the value to redeem the slave. The flag marks that the item returns to the seller. If that were the only difference, a base of ten should become just eleven, not a hundred. -/
namespace Talmud.PenaltyForSellingToAGentile
open Catalog

def paragraph7 : List String := ["דוקא", "או", "לאו", "דוקא", "תא", "שמע", "דאמר", "ר'", "יהושע", "בן", "לוי", "המוכר", "עבדו", "לעובד", "כוכבים", "קונסין", "אותו", "עד", "עשרה", "בדמיו", "שאני", "עבד", "דלא", "הדר", "ליה"]
def paragraph8 : List String := ["בהמה", "מאי", "טעמא", "משום", "דקא", "הדרא", "ליה", "ניקנסיה", "טפי", "חד", "אלא", "עבד", "מילתא", "דלא", "שכיחא", "היא", "וכל", "מילתא", "דלא", "שכיחא", "לא", "גזרו", "ביה", "רבנן:"]

def words : List String := paragraph7 ++ paragraph8
abbrev slaveFine (value : Nat) (soldToGentile : Bool) : Nat := if soldToGentile then 10 * value else 0
abbrev penalty (returns : Bool) (base : Nat) : Nat := if returns then base + 1 else base

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 7).take 4 = ["ר'", "יהושע", "בן", "לוי"]) else
  false

theorem textualCase (v : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 15).take 5 = ["קונסין", "אותו", "עד", "עשרה", "בדמיו"]) ∧
    (slaveFine v true = 10 * v) := by
  refine ⟨by decide, ?_⟩
  simp [slaveFine]

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 32).take 3 = ["ניקנסיה", "טפי", "חד"]) ∧
    (n = 10 → penalty true n = 11) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

end Talmud.PenaltyForSellingToAGentile
