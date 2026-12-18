import VerifiedTalmud.Catalog
/-! 80a:1. Elazar ben Matya introduces the verse at Pesachim 79b:20. Compare the preceding majority rule with a reading that discounts a margin of one. This comparison assumes larger margins still count. Count the impure group first. Test the arithmetic behind Elazar ben Matya’s objection without deriving any ruling about tribes. -/
namespace Talmud.OnePersonAndTheCommunity
open Catalog

def words : List String := ["(דברים", "טז,", "ה)", "לא", "תוכל", "לזבוח", "את", "הפסח", "באחד", "שעריך"]

def context79bp20 : List String := ["ר\"א", "בן", "מתיא", "אומר", "אין", "היחיד", "מכריע", "את", "הציבור", "לטומאה", "שנאמר"]
abbrev more1894 (a b : Nat) := b + 1 < a
def inPassage (p : Person) : Bool :=
  if p = «rebbi-eleazar-b-matthias» then decide ((context79bp20.drop 0).take 3 = ["ר\"א", "בן", "מתיא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rebbi-eleazar-b-matthias» = true ∧
     (words.drop 3).take 7 = ["לא", "תוכל", "לזבוח", "את", "הפסח", "באחד", "שעריך"]) ∧
    ((b < a ∧ ¬ more1894 a b) ↔ a = b + 1) := by
  refine ⟨by decide, ?_⟩
  unfold more1894
  omega

theorem consequence (a b : Nat) :
    (inPassage «rebbi-eleazar-b-matthias» = true ∧
     (words.drop 8).take 2 = ["באחד", "שעריך"]) ∧
    (more1894 a b ↔ b < a-1) := by
  refine ⟨by decide, ?_⟩
  unfold more1894
  omega

end Talmud.OnePersonAndTheCommunity
