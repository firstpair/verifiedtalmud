import VerifiedTalmud.Catalog
/-! 86b:21–22. The first flag marks a document signed by witnesses; the second marks the view, credited to Rabbi Elazar, that witnesses to delivery effect the divorce. Rabbi Ya’akov bar Idi reports Rabbi Yehoshua ben Levi’s ruling like Rabbi Elazar. Rabbi Elazar is not named because the catalog cannot settle which Tanna of that name is meant. He speaks only for the Sages; with delivery witnesses the document has the force of a divorce. -/
namespace Talmud.NotEvenAScentOfADivorce
open Catalog

def paragraph21 : List String := ["וכן", "אמר", "ר'", "יעקב", "בר", "אידי", "אמר", "ר'", "יהושע", "בן", "לוי", "הלכה", "כר'", "אלעזר", "בגיטין", "ורבי", "ינאי", "אמר", "אפילו", "ריח", "הגט", "אין", "בו"]
def paragraph22 : List String := ["ורבי", "ינאי", "לית", "ליה", "דר'", "אלעזר", "הכי", "קאמר", "לרבנן", "אפילו", "ריח", "הגט", "אין", "בו"]

def words : List String := paragraph21 ++ paragraph22
abbrev hasScent (signed deliveryWitnesses : Bool) : Bool := signed || deliveryWitnesses

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 5).take 1 = ["אידי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 10).take 1 = ["לוי"]) else
  if p = «rabbi-yannai» then decide ((words.drop 16).take 1 = ["ינאי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 18).take 5 = ["אפילו", "ריח", "הגט", "אין", "בו"]) ∧
    (hasScent false e = false ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 29).take 3 = ["הכי", "קאמר", "לרבנן"]) ∧
    (hasScent false true = true ∧ hasScent true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotEvenAScentOfADivorce
