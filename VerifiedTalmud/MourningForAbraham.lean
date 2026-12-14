import VerifiedTalmud.Catalog
/-! 91a:17. Record the person mourned in this paragraph. The leaders of the nations are the mourners. The record of the mourned is limited to the one named. -/
namespace Talmud.MourningForAbraham
open Catalog

def words : List String := ["ואמר", "רב", "חנן", "בר", "רבא", "אמר", "רב", "אותו", "היום", "שנפטר", "אברהם", "אבינו", "מן", "העולם", "עמדו", "כל", "גדולי", "אומות", "העולם", "בשורה", "ואמרו", "אוי", "לו", "לעולם", "שאבד"]

abbrev mourned (p : Person) : Bool := decide (p = «abraham»)

def inPassage (p : Person) : Bool :=
  if p = «rav-hanan-b-rabbah» then decide ((words.drop 2).take 3 = ["חנן", "בר", "רבא"]) else
  if p = «rav» then decide ((words.drop 5).take 3 = ["אמר", "רב", "אותו"]) else
  if p = «abraham» then decide ((words.drop 10).take 1 = ["אברהם"]) else
  false

theorem textualCase  :
    (inPassage «rav-hanan-b-rabbah» = true ∧
     inPassage «rav» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 7).take 7 = ["אותו", "היום", "שנפטר", "אברהם", "אבינו", "מן", "העולם"]) ∧
    (mourned «abraham» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-hanan-b-rabbah» = true ∧
     inPassage «rav» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 14).take 6 = ["עמדו", "כל", "גדולי", "אומות", "העולם", "בשורה"]) ∧
    (∀ p : Person, mourned p = true → p = «abraham») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.MourningForAbraham
