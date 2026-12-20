import VerifiedTalmud.Catalog
/-! 31a:16. Use the translation’s example of ordinary meat weighing a hundred dinars. Equal pans of any common tare balance exactly when the firstborn portion weighs the same as the ordinary portion. Restrict the comparison to firstborn meat and the ordinary disqualified offering whose value goes to the sanctuary. The exception concerns commercial weighing by a standard. Portion against portion remains possible. -/
namespace Talmud.WeighingOnePortionAgainstAnother
open Catalog

def words : List String := ["ושוקלין", "מנה", "כנגד", "מנה", "בבכור:"]
def context31ap14 : List String := ["מתני׳", "כל", "פסולי", "המוקדשין", "הנאתן", "להקדש", "נמכרין", "באיטליז", "ונשחטין", "באיטליז", "ונשקלין", "בליטרא"]
def context31ap15 : List String := ["חוץ", "מן", "הבכור", "והמעשר", "שהנייתן", "לבעלים", "פסולי", "המוקדשין", "הנייתן", "להקדש"]


def balance (firstborn other tare : Nat) := firstborn + tare = other + tare
def permitted (firstborn standardWeight : Bool) := !firstborn || !standardWeight

theorem mass (meat tare : Nat) :
    ((context31ap14.drop 10).take 2 = ["ונשקלין", "בליטרא"] ∧
     (words.drop 0).take 5 = ["ושוקלין", "מנה", "כנגד", "מנה", "בבכור:"]) ∧
    (balance meat 100 tare ↔ meat = 100) := by
  refine ⟨by decide, ?_⟩
  unfold balance
  omega

theorem method (special : Bool) :
    ((context31ap15.drop 0).take 6 = ["חוץ", "מן", "הבכור", "והמעשר", "שהנייתן", "לבעלים"] ∧
     (words.drop 1).take 3 = ["מנה", "כנגד", "מנה"]) ∧
    (permitted special true ≠ permitted special false ↔ special = true) := by
  refine ⟨by decide, ?_⟩
  cases special <;> decide

end Talmud.WeighingOnePortionAgainstAnother
