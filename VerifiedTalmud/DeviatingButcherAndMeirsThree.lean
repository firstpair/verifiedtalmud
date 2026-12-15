import VerifiedTalmud.Catalog
/-! 99b:9–10. Shmuel answers that he spoke according to Rabbi Meir: one who damages is negligent, like one told to slaughter here who slaughtered there. The first flag says Rabbi Meir’s view is followed, the second that the animal was spoiled. Shmuel is named only in the English, so he is not listed. The mnemonic קל״ן stands for three statements of Rabbi Meir, one for each letter: he tied it, to the pit, and the bent arm. Each letter counts one. -/
namespace Talmud.DeviatingButcherAndMeirsThree
open Catalog

def paragraph9 : List String := ["אתא", "ההוא", "מרבנן", "קא", "מותיב", "ליה", "א\"ל", "השתא", "שקלת", "מאי", "דשקל", "חברך", "קאמינא", "לכו", "אנא", "רבי", "מאיר", "וקאמריתו", "לי", "רבנן", "אמאי", "לא", "דייקת", "מילי", "שאני", "אומר", "מזיק", "הוא", "פושע", "הוא", "נעשה", "כאומר", "לו", "שחוט", "לי", "מכאן", "ושחט", "לו", "מכאן", "מאן", "אית", "ליה", "האי", "סברא", "רבי", "מאיר", "דאמר", "מבעי", "ליה", "למירמי", "אנפשיה"]
def paragraph10 : List String := ["הי", "רבי", "מאיר", "אילימא", "[הא]", "רבי", "מאיר", "(קל\"ן", "סימן)"]

def words : List String := paragraph9 ++ paragraph10
abbrev liableAsDamager (meirView spoiled : Bool) : Bool := meirView && spoiled
abbrev meirStatements (k l n : Nat) : Nat := k + l + n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 14).take 3 = ["אנא", "רבי", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 26).take 4 = ["מזיק", "הוא", "פושע", "הוא"]) ∧
    (liableAsDamager true true = true ∧ liableAsDamager m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (k l n : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 51).take 4 = ["הי", "רבי", "מאיר", "אילימא"]) ∧
    (k = 1 → l = 1 → n = 1 → meirStatements k l n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold meirStatements
  omega

end Talmud.DeviatingButcherAndMeirsThree
