import VerifiedTalmud.Catalog
/-! 29a:15. From the lecture Rav Hisda arranged for Rabbana Ukva, who is left unnamed since his identity is not settled. The flags mark exact measuring and measuring so as not to spoil a dish, as the baker does with spices. A kav or two kavim, without concern for measuring. -/
namespace Talmud.ScoopingBarleyWithAKav
open Catalog

def words : List String := ["אדבריה", "רב", "חסדא", "לרבנא", "עוקבא", "ודרש", "לא", "ימדוד", "אדם", "שעורים", "ויתן", "לפני", "בהמתו", "ביו\"ט", "אבל", "קודר", "הוא", "קב", "או", "קבים", "ונותן", "לפני", "בהמתו", "ואינו", "חושש", "והנחתום", "מודד", "תבלין", "ונותן", "לתוך", "קדרתו", "כדי", "שלא", "יקדיח", "תבשילו"]

abbrev measuringForbidden (exactMeasure forTaste : Bool) := exactMeasure && !forTaste
abbrev scoop (kavim : Nat) : Bool := decide (kavim ≤ 2)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 1 = ["חסדא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 6).take 7 = ["לא", "ימדוד", "אדם", "שעורים", "ויתן", "לפני", "בהמתו"]) ∧
    (measuringForbidden true false = true ∧ measuringForbidden m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (k : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 15).take 5 = ["קודר", "הוא", "קב", "או", "קבים"]) ∧
    (scoop 1 = true ∧ scoop 2 = true ∧ scoop (3 + k) = false) := by
  refine ⟨by decide, ?_⟩
  simp [scoop] <;> (try split) <;> omega

end Talmud.ScoopingBarleyWithAKav
