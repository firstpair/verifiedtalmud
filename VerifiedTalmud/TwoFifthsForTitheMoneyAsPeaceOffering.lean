import VerifiedTalmud.Catalog
/-! 82a:8–9. Two fifths: one for the sacrificial sanctity, one for the second tithe; any smaller count is at most one. First flag: second-tithe money counts as non-sacred; second: it was designated for a peace offering. The baraita follows Rabbi Yehuda (the Tanna rabbi-yehudah-b-ilai), for whom the money is non-sacred, so the peace-offering sanctity takes effect. -/
namespace Talmud.TwoFifthsForTitheMoneyAsPeaceOffering
open Catalog

def paragraph8 : List String := ["מיתיבי", "המתפיס", "מעות", "מעשר", "שני", "לשלמים", "כשהוא", "פודן", "מוסיף", "עליהם", "שני", "חומשין", "אחד", "לקדש", "ואחד", "למעשר"]
def paragraph9 : List String := ["מי", "סברת", "דברי", "הכל", "היא", "הא", "מני", "רבי", "יהודה", "היא:"]

def words : List String := paragraph8 ++ paragraph9
abbrev fifths : Nat := 2
abbrev sanctityTakes (titheMoneyNonSacred designated : Bool) : Bool := titheMoneyNonSacred && designated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 4 = ["מוסיף", "עליהם", "שני", "חומשין"]) ∧
    (fifths = 2 ∧ (k < fifths → k ≤ 1)) := by
  refine ⟨by decide, ?_⟩
  unfold fifths
  omega

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 5 = ["הא", "מני", "רבי", "יהודה", "היא:"]) ∧
    (sanctityTakes true true = true ∧ sanctityTakes false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoFifthsForTitheMoneyAsPeaceOffering
