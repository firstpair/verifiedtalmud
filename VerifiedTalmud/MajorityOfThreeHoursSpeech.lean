import VerifiedTalmud.Catalog
/-! 63a:5. Rav Ashi transmits Rabbi Elazar’s measure in terms of the amount of speech in three hours. If that amount is represented in equal units, reaching half exactly does not reach a majority. For any integral count representing the usual speech over three hours, the least whole count above half is one more than the quotient on division by two. No constant rate per hour is assumed. -/
namespace Talmud.MajorityOfThreeHoursSpeech
open Catalog

def words : List String := ["תנא", "השכים", "ושנה", "פרקו", "אין", "זה", "רוק", "תפל", "ועד", "כמה", "אמר", "רב", "יהודה", "בר", "שילא", "אמר", "רב", "אשי", "אמר", "רבי", "אלעזר", "כל", "שיצא", "רוב", "דבורו", "של", "שלש", "שעות"]

def most (spoken ordinary : Nat) := ordinary < 2*spoken

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 16).take 2 = ["רב", "אשי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 19).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (s n : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 15).take 6 = ["אמר", "רב", "אשי", "אמר", "רבי", "אלעזר"] ∧
     (words.drop 21).take 7 = ["כל", "שיצא", "רוב", "דבורו", "של", "שלש", "שעות"]) ∧
    (s*2 = n → ¬ most s n ∧ most (s+1) n) := by
  refine ⟨by decide, ?_⟩
  unfold most
  omega

theorem consequence (s n : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 23).take 5 = ["רוב", "דבורו", "של", "שלש", "שעות"]) ∧
    (most s n ↔ n/2+1 ≤ s) := by
  refine ⟨by decide, ?_⟩
  unfold most
  omega

end Talmud.MajorityOfThreeHoursSpeech
