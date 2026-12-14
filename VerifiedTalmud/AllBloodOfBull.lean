import VerifiedTalmud.Catalog
/-! 25a:7. A true flag means all the blood of the bull was received. Measure the blood received and the whole in one unit. The rejected reading would have allowed a part. -/
namespace Talmud.AllBloodOfBull
open Catalog

def words : List String := ["מדם", "הפר", "דם", "מהפר", "יקבלנו", "דאי", "סלקא", "דעתך", "מדם", "הפר", "כדכתיב", "מדם", "ואפילו", "מקצת", "דם", "והאמר", "רב", "השוחט", "צריך", "שיקבל", "את", "כל", "דמו", "של", "פר", "שנאמר", "(ויקרא", "ד,", "ז)", "ואת", "כל", "דמו", "ישפוך"]

abbrev valid (all : Bool) := all

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 15).take 2 = ["והאמר", "רב"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 17).take 8 = ["השוחט", "צריך", "שיקבל", "את", "כל", "דמו", "של", "פר"]) ∧
    (valid a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (part whole : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 12).take 3 = ["ואפילו", "מקצת", "דם"]) ∧
    (part < whole → part ≠ whole) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AllBloodOfBull
