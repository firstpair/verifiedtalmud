import VerifiedTalmud.Catalog
/-! 26b:12. In the answer to Ravina, an owner redeeming at the second jubilee satisfies the requirement of another redeemer. Only the owner’s case changes between the two periods. Under this explanation of Rabbi Eliezer, the eligibility condition gives the same answer for owner and outsider exactly in the second period. -/
namespace Talmud.RavinaAndSecondJubileeRedemption
open Catalog

def words : List String := ["א\"ל", "רבינא", "לרב", "אשי", "האנן", "לא", "תנן", "הכי", "רבי", "אליעזר", "אומר", "אין", "הכהנים", "נכנסין", "לתוכה", "עד", "שיגאלנה", "אחר", "אמר", "ליה", "בעלים", "ביובל", "שני", "כאחר", "דמו"]

def countsAsOther (owner second : Bool) := !owner || second

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["לרב", "אשי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 7 = ["אין", "הכהנים", "נכנסין", "לתוכה", "עד", "שיגאלנה", "אחר"] ∧
     (words.drop 20).take 5 = ["בעלים", "ביובל", "שני", "כאחר", "דמו"]) ∧
    (countsAsOther o true ≠ countsAsOther o false ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (s : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 10 = ["רבי", "אליעזר", "אומר", "אין", "הכהנים", "נכנסין", "לתוכה", "עד", "שיגאלנה", "אחר"] ∧
     (words.drop 20).take 5 = ["בעלים", "ביובל", "שני", "כאחר", "דמו"]) ∧
    (countsAsOther true s = countsAsOther false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RavinaAndSecondJubileeRedemption
