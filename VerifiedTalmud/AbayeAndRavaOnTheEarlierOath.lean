import VerifiedTalmud.Catalog
/-! 108b:9–11. In the case of an identified thief, Abaye allows the unpaid custodian to choose an oath. Rava reads Rav Huna bar Avin’s report as allowing reliance on a previous oath. These options differ exactly for an unpaid custodian without one. Where reliance on the original oath is available under Rava’s reconciliation, both the status of the custodian and the timing of the oath are determined. A new oath is not being offered as an alternative to litigation. -/
namespace Talmud.AbayeAndRavaOnTheEarlierOath
open Catalog

def paragraph9 : List String := ["אתמר", "נגנבה", "באונס", "והוכר", "הגנב", "אמר", "אביי", "אם", "שומר", "חנם", "הוא", "רצה", "עושה", "עמו", "דין", "רצה", "נשבע", "אם", "שומר", "שכר", "הוא", "עושה", "עמו", "דין", "ואינו", "נשבע", "רבא", "אמר", "אחד", "זה", "ואחד", "זה", "עושה", "עמו", "דין", "ואינו", "נשבע"]
def paragraph10 : List String := ["לימא", "פליגא", "אדרב", "הונא", "בר", "אבין", "דשלח", "רב", "הונא", "בר", "אבין", "נגנבה", "באונס", "והוכר", "הגנב", "אם", "שומר", "חנם", "הוא", "רצה", "עושה", "עמו", "דין", "רצה", "נשבע", "ואם", "שומר", "שכר", "הוא", "עושה", "עמו", "דין", "ואינו", "נשבע"]
def paragraph11 : List String := ["אמר", "לך", "רבא", "הכא", "במאי", "עסקינן", "כגון", "שקדם", "ונשבע", "והא", "רצה", "עושה", "עמו", "דין", "רצה", "נשבע", "קאמר", "הכי", "קאמר", "רצה", "שומר", "חנם", "עומד", "בשבועתו", "רצה", "עושה", "עמו", "דין"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
def maySwear (paid : Bool) := !paid
def mayStand (paid previous : Bool) := !paid && previous

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 6).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 26).take 1 = ["רבא"]) else
  if p = «rav-huna-b-avin» then decide ((words.drop 44).take 4 = ["רב", "הונא", "בר", "אבין"]) else
  false

theorem textualCase (p e : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-huna-b-avin» = true ∧
     (words.drop 5).take 12 = ["אמר", "אביי", "אם", "שומר", "חנם", "הוא", "רצה", "עושה", "עמו", "דין", "רצה", "נשבע"] ∧
     (words.drop 26).take 11 = ["רבא", "אמר", "אחד", "זה", "ואחד", "זה", "עושה", "עמו", "דין", "ואינו", "נשבע"] ∧
     (words.drop 77).take 3 = ["כגון", "שקדם", "ונשבע"]) ∧
    (maySwear p ≠ mayStand p e ↔ p = false ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> decide

theorem consequence (p e : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-huna-b-avin» = true ∧
     (words.drop 62).take 9 = ["ואם", "שומר", "שכר", "הוא", "עושה", "עמו", "דין", "ואינו", "נשבע"] ∧
     (words.drop 90).take 9 = ["רצה", "שומר", "חנם", "עומד", "בשבועתו", "רצה", "עושה", "עמו", "דין"]) ∧
    (mayStand p e = true ↔ p = false ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> decide

end Talmud.AbayeAndRavaOnTheEarlierOath
