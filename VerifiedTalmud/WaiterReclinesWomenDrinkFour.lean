import VerifiedTalmud.Catalog
/-! 108a:13–14. The flags mark an olive-bulk of matza and reclining. Rabbi Yehoshua ben Levi (written ריב"ל) says a waiter who ate it reclining has fulfilled his duty; the Gemara infers that he must recline. Rabbi Yehoshua ben Levi obliges women in the same four cups. The model counts the cups owed at a table of men and women: four each. -/
namespace Talmud.WaiterReclinesWomenDrinkFour
open Catalog

def paragraph13 : List String := ["איבעיא", "להו", "שמש", "מאי", "תא", "שמע", "דאמר", "ריב\"ל", "השמש", "שאכל", "כזית", "מצה", "כשהוא", "מיסב", "יצא", "מיסב", "אין", "לא", "מיסב", "לא", "שמע", "מינה", "בעי", "הסיבה", "שמע", "מינה"]
def paragraph14 : List String := ["ואמר", "ר'", "יהושע", "בן", "לוי", "נשים", "חייבות", "בארבעה", "כוסות", "הללו"]

def words : List String := paragraph13 ++ paragraph14
abbrev fulfilled (ateOliveBulk reclined : Bool) := ateOliveBulk && reclined
abbrev cupsAtTable (men women : Nat) : Nat := 4 * (men + women)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 28).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 8).take 7 = ["השמש", "שאכל", "כזית", "מצה", "כשהוא", "מיסב", "יצא"]) ∧
    (fulfilled true true = true ∧ fulfilled a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (m w : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 31).take 5 = ["נשים", "חייבות", "בארבעה", "כוסות", "הללו"]) ∧
    (cupsAtTable 1 1 = 8 ∧ cupsAtTable m (w + 1) = cupsAtTable m w + 4) := by
  refine ⟨by decide, ?_⟩
  unfold cupsAtTable
  omega

end Talmud.WaiterReclinesWomenDrinkFour
