import VerifiedTalmud.Catalog
/-! 43a:9. Beit Shammai penalize him both ways: he pays the higher of the value when he took it and the value later; the numbers are two sample values. Beit Hillel fix the value at the time of removal; Rabbi Akiva (ר״ע, an unambiguous abbreviation) fixes it at the time of the claim, so with a value that rose from 3 to 5 the three opinions give 5, 3 and 5. -/
namespace Talmud.MisappropriatedDepositThreeValuations
open Catalog

def words : List String := ["מתני׳", "השולח", "יד", "בפקדון", "בית", "שמאי", "אומרים", "ילקה", "בחסר", "וביתר", "ובית", "הלל", "אומרים", "כשעת", "הוצאה", "ר\"ע", "אומר", "כשעת", "התביעה:"]

abbrev payShammai (atTaking atClaim : Nat) : Nat := max atTaking atClaim
abbrev payHillel (atRemoval atClaim : Nat) : Nat := atRemoval
abbrev payAkiva (atRemoval atClaim : Nat) : Nat := atClaim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 15).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 6 = ["בית", "שמאי", "אומרים", "ילקה", "בחסר", "וביתר"]) ∧
    (payShammai 5 3 = 5 ∧ payShammai 3 5 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 10).take 5 = ["ובית", "הלל", "אומרים", "כשעת", "הוצאה"]) ∧
    (payHillel 3 5 = 3 ∧ payAkiva 3 5 = 5 ∧ payShammai 3 5 = payAkiva 3 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MisappropriatedDepositThreeValuations
