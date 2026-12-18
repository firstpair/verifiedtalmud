import VerifiedTalmud.Catalog
/-! 75a:5. Isolate the condition attributed to this particular desire. The model asks whether marriage preserves the relevant feature, with no claim about treatment or permission. The appeal makes the forbidden character essential to the desire in this explanation. Only under that premise does the comparison turn on marital status. -/
namespace Talmud.MarriageAndTheProverbOfStolenWater
open Catalog

def words : List String := ["ולינסבה", "מינסב", "לא", "מייתבה", "דעתיה", "כדר'", "יצחק", "דא\"ר", "יצחק", "מיום", "שחרב", "בית", "המקדש", "ניטלה", "טעם", "ביאה", "וניתנה", "לעוברי", "עבירה", "שנאמר", "(משלי", "ט,", "יז)", "מים", "גנובים", "ימתקו", "ולחם", "סתרים", "ינעם:"]

abbrev proposedRelief1364 (requiresForbidden marriedToHer : Bool) := !requiresForbidden || !marriedToHer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 6).take 1 = ["יצחק"]) else
  false

theorem textualCase (requires : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 5 = ["ולינסבה", "מינסב", "לא", "מייתבה", "דעתיה"]) ∧
    (proposedRelief1364 requires true = false ↔ requires = true) := by
  refine ⟨by decide, ?_⟩
  cases requires <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 23).take 6 = ["מים", "גנובים", "ימתקו", "ולחם", "סתרים", "ינעם:"]) ∧
    (proposedRelief1364 r true ≠ proposedRelief1364 r false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MarriageAndTheProverbOfStolenWater
