import VerifiedTalmud.Catalog
/-! 116a:13. Rabbi Yehuda HaNasi’s answer to Rav leaves ordinary wages to the rescuer. Model the promised excess as conditional on completion. The worker whom Rav cites supplies the comparison. The next page treats the commissioned errand as performed independently of recovery or death. A positive excess distinguishes payment for that completed errand from the attempted rescue. -/
namespace Talmud.TheCommissionAndItsResult
open Catalog

def words : List String := ["איתיביה", "השוכר", "את", "הפועל"]
def context116ap12 : List String := ["בעא", "מיניה", "רב", "מרבי", "ירד", "להציל", "ולא", "הציל", "מהו", "אמר", "לו", "וזו", "שאילה", "אין", "לו", "אלא", "שכרו"]
def context116bp1 : List String := ["להביא", "כרוב", "ודורמסקנין", "לחולה", "והלך", "ומצאו", "שמת", "או", "שהבריא", "נותן", "לו", "שכרו", "משלם"]
def context116bp2 : List String := ["א\"ל", "מי", "דמי", "התם", "עביד", "שליח", "שליחותיה", "הכא", "לא", "עביד", "שליח", "שליחותיה:"]


def pay (completed : Bool) (ordinary premium : Nat) :=
  ordinary + if completed then premium else 0

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context116ap12.drop 2).take 1 = ["רב"]) else
  if p = «rabi» then decide ((context116ap12.drop 3).take 1 = ["מרבי"]) else
  false

theorem rescue (wage extra : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     (context116bp2.drop 3).take 9 = ["התם", "עביד", "שליח", "שליחותיה", "הכא", "לא", "עביד", "שליח", "שליחותיה:"] ∧
     (words.drop 0).take 4 = ["איתיביה", "השוכר", "את", "הפועל"]) ∧
    (pay false wage extra = wage ∧ pay true wage extra - pay false wage extra = extra) := by
  refine ⟨by decide, ?_⟩
  simp [pay]

theorem messenger (wage extra : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     (context116bp1.drop 4).take 9 = ["והלך", "ומצאו", "שמת", "או", "שהבריא", "נותן", "לו", "שכרו", "משלם"] ∧
     (context116bp2.drop 3).take 9 = ["התם", "עביד", "שליח", "שליחותיה", "הכא", "לא", "עביד", "שליח", "שליחותיה:"] ∧
     (words.drop 1).take 3 = ["השוכר", "את", "הפועל"]) ∧
    (pay false wage extra < pay true wage extra ↔ 0 < extra) := by
  refine ⟨by decide, ?_⟩
  simp [pay]

end Talmud.TheCommissionAndItsResult
