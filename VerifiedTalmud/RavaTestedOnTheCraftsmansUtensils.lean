import VerifiedTalmud.Catalog
/-! 13a:16–17. One mishna forbids bringing utensils from the craftsman, the other permits it. On the intermediate days, when the owner trusts the craftsman, it is forbidden. The first flag marks the fourteenth of Nisan, the second that he trusts the craftsman. On the fourteenth it is permitted; on the intermediate days only when he does not trust him (the alternative answer). -/
namespace Talmud.RavaTestedOnTheCraftsmansUtensils
open Catalog

def paragraph16 : List String := ["ואין", "מביאין", "כלים", "מבית", "האומן:", "אמר", "רב", "פפא", "בדיק", "לן", "רבא", "תנן", "אין", "מביאין", "כלים", "מבית", "האומן", "ורמינהו", "מוליכין", "ומביאין", "כלים", "מבית", "האומן", "ואע\"פ", "שאינן", "לצורך", "המועד"]
def paragraph17 : List String := ["ושנינן", "ליה", "כאן", "בארבעה", "עשר", "כאן", "בחולו", "של", "מועד", "איבעית", "אימא", "הא", "והא", "בחולו", "של", "מועד", "כאן", "במאמינו", "כאן", "בשאינו", "מאמינו"]

def words : List String := paragraph16 ++ paragraph17
abbrev mayBring (fourteenth trusts : Bool) : Bool := fourteenth || !trusts

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 6).take 2 = ["רב", "פפא"]) else
  if p = «rava» then decide ((words.drop 10).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 7 = ["תנן", "אין", "מביאין", "כלים", "מבית", "האומן", "ורמינהו"]) ∧
    (mayBring false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d t : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 29).take 7 = ["כאן", "בארבעה", "עשר", "כאן", "בחולו", "של", "מועד"]) ∧
    (mayBring d t = true ↔ d = true ∨ t = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases t <;> decide

end Talmud.RavaTestedOnTheCraftsmansUtensils
