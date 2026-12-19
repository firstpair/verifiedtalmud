import VerifiedTalmud.Catalog
/-! 61b:4. In Rabbi Ḥanina ben Gamliel’s parable the last son can give two hundred zuz for a particular field. Record only entitlements supplied by this instruction. If he does not pay, the express alternative confers a share with his brothers. Hold the affirmative clause fixed and omit just the fallback clause. The allocations differ exactly for nonpayment. -/
namespace Talmud.AnExpressFallbackInheritance
open Catalog

def words : List String := ["מי", "גרם", "לו", "לירש", "עם", "אחיו", "בשאר", "נכסים", "כפילו", "גרם", "לו"]

def context61bp3 : List String := ["תניא", "אמר", "רבי", "חנינא", "בן", "גמליאל", "משל", "למה", "הדבר", "דומה", "לאדם", "שהיה", "מחלק", "נכסיו", "לבניו", "אמר", "פלוני", "בני", "יירש", "שדה", "פלונית", "ופלוני", "בני", "יירש", "שדה", "פלונית", "ופלוני", "בני", "יתן", "מאתים", "זוז", "ויירש", "שדה", "פלונית", "ואם", "לא", "יתן", "יירש", "עם", "אחיו", "בשאר", "נכסים"]
def distribution (paid fallback : Bool) := (paid, !paid && fallback)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-gamliel» then decide ((context61bp3.drop 2).take 4 = ["רבי", "חנינא", "בן", "גמליאל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 0).take 8 = ["מי", "גרם", "לו", "לירש", "עם", "אחיו", "בשאר", "נכסים"]) ∧
    (((context61bp3.drop 28).take 14 = ["יתן", "מאתים", "זוז", "ויירש", "שדה", "פלונית", "ואם", "לא", "יתן", "יירש", "עם", "אחיו", "בשאר", "נכסים"]) ∧ ((distribution false f).2 = f ∧ (distribution false f).1 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (paid : Bool) :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 8).take 3 = ["כפילו", "גרם", "לו"]) ∧
    (((context61bp3.drop 28).take 14 = ["יתן", "מאתים", "זוז", "ויירש", "שדה", "פלונית", "ואם", "לא", "יתן", "יירש", "עם", "אחיו", "בשאר", "נכסים"]) ∧ (distribution paid true ≠ distribution paid false ↔ paid = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases paid <;> decide

end Talmud.AnExpressFallbackInheritance
