import VerifiedTalmud.Catalog
/-! 30a:30–31. The first flag marks that the two witnesses testify together. The second marks Rabbi Natan’s view. The flags mark an oath and a monetary obligation as the possible effects of one witness. -/
namespace Talmud.WitnessesHeardApart
open Catalog

def paragraph30 : List String := ["ואין", "עדותן", "מתקיימת", "בב\"ד", "עד", "שיעידו", "שניהן", "כאחד", "ר'", "נתן", "אומר", "שומעין", "דבריו", "של", "זה", "היום", "וכשיבא", "חבירו", "למחר", "שומעין", "דבריו", "במאי", "קמיפלגי", "איבעית", "אימא", "סברא", "איבעית", "אימא", "קרא"]
def paragraph31 : List String := ["אב\"א", "סברא", "מר", "סבר", "עד", "אחד", "כי", "אתי", "לשבועה", "אתי", "לממונא", "לא", "אתי"]

def words : List String := paragraph30 ++ paragraph31
abbrev heard (together natanView : Bool) := together || natanView
abbrev singleWitness (forOath forMoney : Bool) := forOath && !forMoney

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 9).take 2 = ["נתן", "אומר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 4).take 4 = ["עד", "שיעידו", "שניהן", "כאחד"] ∧
     (words.drop 11).take 5 = ["שומעין", "דבריו", "של", "זה", "היום"]) ∧
    (heard false n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (o m : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 33).take 9 = ["עד", "אחד", "כי", "אתי", "לשבועה", "אתי", "לממונא", "לא", "אתי"]) ∧
    (singleWitness o m = true ↔ o = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases m <;> decide

end Talmud.WitnessesHeardApart
