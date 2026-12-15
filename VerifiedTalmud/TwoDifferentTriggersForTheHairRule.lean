import VerifiedTalmud.Catalog
/-! 7b:9–10. Rav Nahman bar Yitzhak’s objection favors bodily hair in both cases. Assume the hair itself is unchanged. The aligned reply treats change at death as relevant to the first case and the prior verdict as sufficient in the second. -/
namespace Talmud.TwoDifferentTriggersForTheHairRule
open Catalog

def paragraph9 : List String := ["קשיא", "ליה", "לרב", "נחמן", "בר", "יצחק", "והא", "דומיא", "דבהמה", "קתני", "מה", "התם", "גופיה", "אף", "ה\"נ", "גופיה"]
def paragraph10 : List String := ["אלא", "א\"ר", "נחמן", "זו", "מיתתה", "אוסרתה", "וזו", "גמר", "דינה", "אוסרתה"]

def words : List String := paragraph9 ++ paragraph10
inductive Trigger where | death | verdict deriving DecidableEq
abbrev barred (changed : Bool) : Trigger → Bool | .death => changed | .verdict => true

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 2).take 4 = ["לרב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 6).take 4 = ["והא", "דומיא", "דבהמה", "קתני"] ∧
     (words.drop 13).take 3 = ["אף", "ה\"נ", "גופיה"]) ∧
    (barred false .death ≠ barred false .verdict) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 19).take 7 = ["זו", "מיתתה", "אוסרתה", "וזו", "גמר", "דינה", "אוסרתה"]) ∧
    (barred c .death ≠ barred c .verdict ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TwoDifferentTriggersForTheHairRule
