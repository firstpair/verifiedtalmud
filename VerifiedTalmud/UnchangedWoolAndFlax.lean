import VerifiedTalmud.Catalog
/-! 17a:16. A true flag marks wool that differs from ordinary wool, as on the hybrid animal discussed. All agree in his statement, so the model has a single rule. -/
namespace Talmud.UnchangedWoolAndFlax
open Catalog

def words : List String := ["אמר", "רבי", "אחא", "בר", "יעקב", "הכל", "מודים", "דאין", "לוקין", "על", "צמרו", "משום", "כלאים", "שנאמר", "(דברים", "כב,", "יא)", "לא", "תלבש", "שעטנז", "מה", "פשתן", "שלא", "נשתנה", "אף", "צמר", "שלא", "נשתנה"]

abbrev lashes (changed : Bool) := !changed

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 2).take 3 = ["אחא", "בר", "יעקב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 20).take 8 = ["מה", "פשתן", "שלא", "נשתנה", "אף", "צמר", "שלא", "נשתנה"]) ∧
    (lashes c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 5).take 8 = ["הכל", "מודים", "דאין", "לוקין", "על", "צמרו", "משום", "כלאים"]) ∧
    (lashes true = false ∧ (lashes a = lashes b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.UnchangedWoolAndFlax
