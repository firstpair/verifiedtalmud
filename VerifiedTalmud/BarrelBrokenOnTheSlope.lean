import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 82b:6–7. The paid bailee pays in any case; the unpaid bailee pays only if negligent. Only an unpaid bailee, and only where the barrel broke on a slope. -/
namespace Talmud.BarrelBrokenOnTheSlope
open Catalog

def paragraph6 : List String := ["אמר", "ר'", "אלעזר", "תברה", "מי", "ששנה", "זו", "לא", "שנה", "זו", "ואתא", "ר'", "יהודה", "למימר", "שומר", "חנם", "ישבע", "נושא", "שכר", "ישלם", "האי", "כי", "דיניה", "והאי", "כי", "דיניה", "ואתא", "רבי", "אליעזר", "למימר", "אין", "גמרא", "כר'", "מאיר", "ומיהו", "תמיה", "אני", "אם", "יכולין", "זה", "וזה", "לישבע"]
def paragraph7 : List String := ["בשלמא", "שומר", "חנם", "משתבע", "דלא", "פשע", "בה", "אלא", "שומר", "שכר", "אמאי", "משתבע", "כי", "לא", "פשע", "נמי", "שלומי", "בעי", "ואפילו", "שומר", "חנם", "נמי", "התינח", "במקום", "מדרון", "שלא", "במקום", "מדרון", "מי", "מצי", "משתבע", "דלא", "פשע", "בה"]

def words : List String := paragraph6 ++ paragraph7
abbrev paysYehuda (paidBailee negligent : Bool) := paidBailee || negligent
abbrev canSwear (paidBailee onSlope : Bool) := !paidBailee && onSlope

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 2 = ["אלעזר", "תברה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 2 = ["יהודה", "למימר"]) else
  if p = «rabbi-meir» then decide ((words.drop 33).take 2 = ["מאיר", "ומיהו"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((paragraph6.drop 27).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (n : Bool) :
    (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 14).take 6 = ["שומר", "חנם", "ישבע", "נושא", "שכר", "ישלם"]) ∧
    (paysYehuda true n = true ∧ paysYehuda false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (p s : Bool) :
    (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 67).take 6 = ["שלא", "במקום", "מדרון", "מי", "מצי", "משתבע"]) ∧
    (canSwear p false = false ∧ canSwear true s = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.BarrelBrokenOnTheSlope
