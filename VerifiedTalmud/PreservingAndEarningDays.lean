import VerifiedTalmud.Catalog
/-! 54b:1, 54b:2. Compare the express credit for quarantine with a suspension that leaves earlier days untouched. Both preserve the starting count, but the gap between their totals equals the intervening days. Translate the two descriptions separately as tree cover and projecting parts of a wall. This classifies the words without assuming that any particular space is impure. -/
namespace Talmud.PreservingAndEarningDays
open Catalog

def paragraph1 : List String := ["ואינו", "סותר", "את", "הקודמים", "ומתחיל", "ומונה", "מיד", "וקרבן", "אין", "לו", "באמת", "אמרו", "ימי", "הזב", "והזבה", "וימי", "הסגרו", "של", "מצורע", "הרי", "אלו", "עולין", "לו:"]
def paragraph2 : List String := ["גמ׳", "ואלו", "הן", "הסככות", "אילן", "המיסך", "על", "הארץ", "ופרעות", "היוצאות", "מן", "הגדר:"]
def context54ap9 : List String := ["וארץ", "העמים", "והגולל", "והדופק", "ורביעית", "דם", "ואהל", "ורובע", "עצמות", "וכלים", "הנוגעים", "במת", "ובימי", "ספרו", "ובימי", "גמרו", "על", "אלו", "אין", "הנזיר", "מגלח"]
def context54ap8 : List String := ["מתני׳", "אבל", "הסככות", "והפרעות", "ובית", "הפרס"]
def words : List String := paragraph1 ++ paragraph2

def credit (earn : Bool) (prior elapsed : Nat) := prior + if earn then elapsed else 0
def overhang (tree wall : Bool) := tree || wall

theorem counting (prior e : Nat) :
    ((context54ap9.drop 12).take 9 = ["ובימי", "ספרו", "ובימי", "גמרו", "על", "אלו", "אין", "הנזיר", "מגלח"] ∧
     (words.drop 0).take 4 = ["ואינו", "סותר", "את", "הקודמים"] ∧
     (words.drop 15).take 8 = ["וימי", "הסגרו", "של", "מצורע", "הרי", "אלו", "עולין", "לו:"]) ∧
    (prior ≤ credit false prior e ∧ credit true prior e - credit false prior e = e) := by
  refine ⟨by decide, ?_⟩
  simp [credit]

theorem examples (tree wall : Bool) :
    ((context54ap8.drop 1).take 5 = ["אבל", "הסככות", "והפרעות", "ובית", "הפרס"] ∧
     (words.drop 27).take 8 = ["אילן", "המיסך", "על", "הארץ", "ופרעות", "היוצאות", "מן", "הגדר:"]) ∧
    (overhang tree wall ≠ (tree && wall) ↔ tree ≠ wall) := by
  refine ⟨by decide, ?_⟩
  cases tree <;> cases wall <;> decide

end Talmud.PreservingAndEarningDays
