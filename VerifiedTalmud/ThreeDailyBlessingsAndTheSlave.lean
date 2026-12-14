import VerifiedTalmud.Catalog
/-! 43b:17–18. Rabbi Meir requires three; dropping one blessing and adding another leaves three. A slave is like a woman, so the blessing about women already covers it; the first flag marks that likeness, the second that the blessing about women was said. -/
namespace Talmud.ThreeDailyBlessingsAndTheSlave
open Catalog

def paragraph17 : List String := ["תניא", "היה", "ר\"מ", "אומר", "חייב", "אדם", "לברך", "שלש", "ברכות", "בכל", "יום", "אלו", "הן", "שעשאני", "ישראל", "שלא", "עשאני", "אשה", "שלא", "עשאני", "בור"]
def paragraph18 : List String := ["רב", "אחא", "בר", "יעקב", "שמעיה", "לבריה", "דהוה", "קא", "מברך", "שלא", "עשאני", "בור", "אמר", "ליה", "כולי", "האי", "נמי", "אמר", "ליה", "ואלא", "מאי", "מברך", "שלא", "עשאני", "עבד", "היינו", "אשה", "עבד"]

def words : List String := paragraph17 ++ paragraph18
abbrev blessingsAfterSwap (dropped added : Nat) : Nat := 3 - dropped + added
abbrev redundant (slaveLikeWoman saidWomanBlessing : Bool) := slaveLikeWoman && saidWomanBlessing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 2 = ["ר\"מ", "אומר"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 21).take 5 = ["רב", "אחא", "בר", "יעקב", "שמעיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 4).take 7 = ["חייב", "אדם", "לברך", "שלש", "ברכות", "בכל", "יום"]) ∧
    (blessingsAfterSwap 0 0 = 3 ∧ blessingsAfterSwap 1 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 46).take 2 = ["היינו", "אשה"]) ∧
    (redundant true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ThreeDailyBlessingsAndTheSlave
