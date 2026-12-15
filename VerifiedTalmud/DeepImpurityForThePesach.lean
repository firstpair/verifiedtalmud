import VerifiedTalmud.Catalog
/-! 81b:5–6. Offerings are 0 the nazirite’s, 1 the Paschal offering. Rabbi Yoḥanan reads “to you” as impurity that is clear to you: only known impurity disqualifies. רשב״ל is Rabbi Shimon ben Lakish. As a road is in the open, so the disqualifying impurity is one in the open; the outcome follows whether it is known. -/
namespace Talmud.DeepImpurityForThePesach
open Catalog

def paragraph5 : List String := ["אשכחן", "נזיר", "עושה", "פסח", "מנלן", "א\"ר", "יוחנן", "אמר", "קרא", "(במדבר", "ט,", "י)", "בדרך", "רחוקה", "לכם", "במחוורת", "לכם"]
def paragraph6 : List String := ["רשב\"ל", "אמר", "כדרך", "מה", "דרך", "בגלוי", "אף", "טומאה", "נמי", "בגלוי"]

def words : List String := paragraph5 ++ paragraph6
abbrev disqualifies (known : Bool) (offering : Nat) : Bool := known && decide (offering < 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 17).take 1 = ["רשב\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 5 = ["בדרך", "רחוקה", "לכם", "במחוורת", "לכם"]) ∧
    (disqualifies true 1 = true ∧ disqualifies false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 20).take 7 = ["מה", "דרך", "בגלוי", "אף", "טומאה", "נמי", "בגלוי"]) ∧
    (disqualifies r 1 = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DeepImpurityForThePesach
