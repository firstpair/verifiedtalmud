import VerifiedTalmud.Catalog
/-! 31a:26. The flags mark a note held in her hands and her statement that it was repaid. Since she held it, she is believed. Rav Naḥman (bar Ya’akov) believed her; another version, outside this section, says he did not. -/
namespace Talmud.TheWomanWhoHeldTheNote
open Catalog

def words : List String := ["ההיא", "איתתא", "דנפק", "שטרא", "מתותי", "ידה", "אמרה", "ליה", "ידענא", "בהאי", "שטרא", "דפריע", "הוה", "הימנה", "רב", "נחמן"]

abbrev believed (heldNote saysRepaid : Bool) : Bool := heldNote && saysRepaid
abbrev ruledBy (p : Person) : Bool := decide (p = «rav-nachman-b-yaakov»)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 14).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 6).take 6 = ["אמרה", "ליה", "ידענא", "בהאי", "שטרא", "דפריע"]) ∧
    (believed true r = r ∧ believed false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 13).take 3 = ["הימנה", "רב", "נחמן"]) ∧
    (ruledBy «rav-nachman-b-yaakov» = true ∧ ∀ p : Person, ruledBy p = true → p = «rav-nachman-b-yaakov») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun p h => of_decide_eq_true h⟩

end Talmud.TheWomanWhoHeldTheNote
