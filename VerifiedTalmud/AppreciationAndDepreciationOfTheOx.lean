import VerifiedTalmud.Catalog
/-! 34a:6–7. The flag says the parties are partners in the goring ox (Rabbi Akiva) rather than creditor and debtor (Rabbi Yishmael). The values 200 and 400 are sample worths of the ox at the time of damage and at trial. On Rabbi Yishmael’s view the payment is fixed when the damage was done. Payment follows its worth at the trial, which fits Rabbi Akiva’s view that they are partners; hence the suggestion that the first clause is Rabbi Yishmael and the last Rabbi Akiva. -/
namespace Talmud.AppreciationAndDepreciationOfTheOx
open Catalog

def paragraph6 : List String := ["אמר", "מר", "שבח", "מזיק", "נותן", "כשעת", "הנזק", "מני", "ר'", "ישמעאל", "היא", "דאמר", "בעל", "חוב", "הוא", "וזוזי", "הוא", "דמסיק", "ליה"]
def paragraph7 : List String := ["אימא", "סיפא", "כחש", "כשעת", "העמדה", "בדין", "אתאן", "לר\"ע", "דאמר", "שותפי", "נינהו", "רישא", "רבי", "ישמעאל", "וסיפא", "ר\"ע"]

def words : List String := paragraph6 ++ paragraph7
abbrev payment (partners : Bool) (atDamage atTrial : Nat) : Nat := if partners then atTrial else atDamage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 30).take 3 = ["רישא", "רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 2).take 5 = ["שבח", "מזיק", "נותן", "כשעת", "הנזק"]) ∧
    (payment false 200 400 = 200 ∧ payment true 200 400 = 400) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 21).take 6 = ["כחש", "כשעת", "העמדה", "בדין", "אתאן", "לר\"ע"]) ∧
    (payment true 200 100 = 100 ∧ payment false 200 100 = 200) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AppreciationAndDepreciationOfTheOx
