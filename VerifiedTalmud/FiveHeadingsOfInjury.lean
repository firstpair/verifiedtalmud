import VerifiedTalmud.Catalog
/-! 83b:1–2. The mishna lists five: damage, pain, healing, loss of time, and humiliation. b and a are his value as a slave in the market before and after the injury. The payment is the difference, which together with his present value restores his former value. -/
namespace Talmud.FiveHeadingsOfInjury
open Catalog

def paragraph1 : List String := ["מתני׳", "החובל", "בחבירו", "חייב", "עליו", "משום", "חמשה", "דברים", "בנזק", "בצער", "בריפוי", "בשבת", "ובושת:"]
def paragraph2 : List String := ["בנזק", "כיצד", "סימא", "את", "עינו", "קטע", "את", "ידו", "שיבר", "את", "רגלו", "רואין", "אותו", "כאילו", "הוא", "עבד", "נמכר", "בשוק", "ושמין", "כמה", "היה", "יפה", "וכמה", "הוא", "יפה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev injuryPayments : List String := ["damage", "pain", "medical costs", "loss of livelihood", "humiliation"]
abbrev damagePaid (before after : Nat) : Nat := before - after

theorem textualCase  :
    ((words.drop 3).take 5 = ["חייב", "עליו", "משום", "חמשה", "דברים"]) ∧
    (injuryPayments.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b a : Nat) :
    ((words.drop 31).take 6 = ["ושמין", "כמה", "היה", "יפה", "וכמה", "הוא"]) ∧
    (a ≤ b → damagePaid b a + a = b) := by
  refine ⟨by decide, ?_⟩
  unfold damagePaid
  omega

end Talmud.FiveHeadingsOfInjury
