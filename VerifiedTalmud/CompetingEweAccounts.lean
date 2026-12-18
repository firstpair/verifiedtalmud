import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 54b:11-12. Rav Pappa bar Shmuel proposes two swatches at birth in place of an earlier one-swatch explanation after shearing. Both proposals are challenged.
MODEL: Test whether one observation could satisfy both descriptions. Compare predictions rather than accepted practice.
-/
namespace Talmud.CompetingEweAccounts
open Catalog

def test (v : Person) (shorn birth : Prop) (count : Nat) (later : Prop) := v=«rav-pappa-b-shmuel» ∧ (later ∧ birth ∧ count=2 ∨ ¬later ∧ shorn ∧ count=1)

def attribution11 : List String := ["ואין", "הרחלים", "יוצאות", "חנונות:", "יתיב", "רב", "אחא", "בר", "עולא", "קמיה", "דרב", "חסדא", "ויתיב", "וקאמר", "משעה", "שגוזזין", "אותה", "טומנין", "לה", "עזק", "בשמן", "ומניחין", "לה", "על", "פדחתה", "כדי", "שלא", "תצטנן", "אמר", "ליה", "רב", "חסדא", "א\"כ", "עשית'", "מר", "עוקבא"]
def attribution12 : List String := ["אלא", "יתיב", "רב", "פפא", "בר", "שמואל", "קמיה", "דרב", "חסדא", "ויתיב", "וקאמר", "בשעה", "שכורעת", "לילד", "טומנין", "לה", "שני", "עזקין", "של", "שמן", "ומניחין", "לה", "אחד", "על", "פדחתה", "ואחד", "על", "הרחם", "כדי", "שתתחמם", "א\"ל", "רב", "נחמן", "אם", "כן", "עשיתה", "ילתא"]

def participant (p : Person) : Bool :=
  if p = «rav-aha-bar-ulla» then decide ((attribution11.drop 5).take 4 = ["רב", "אחא", "בר", "עולא"]) else
  if p = «rav-chisda» then decide ((attribution11.drop 30).take 2 = ["רב", "חסדא"]) else
  if p = «mar-ukva» then decide ((attribution11.drop 34).take 2 = ["מר", "עוקבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((attribution12.drop 31).take 2 = ["רב", "נחמן"]) else
  if p = «yalta» then decide ((attribution12.drop 36).take 1 = ["ילתא"]) else
  false

theorem criterion (s b : Prop) (n : Nat) :
    (participant «rav-aha-bar-ulla» = true ∧
     participant «rav-chisda» = true ∧
     participant «mar-ukva» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «yalta» = true) ∧
    (¬(test «rav-pappa-b-shmuel» s b n False ∧ test «rav-pappa-b-shmuel» s b n True)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (s b : Prop) :
    (participant «rav-aha-bar-ulla» = true ∧
     participant «rav-chisda» = true ∧
     participant «mar-ukva» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «yalta» = true) ∧
    ((∃ n, test «rav-pappa-b-shmuel» s b n False ∧ test «rav-pappa-b-shmuel» s b (n+1) True) ↔ s ∧ b) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨n,h,k⟩
    simp [test] at * <;> grind
  · intro h
    exact ⟨1,by simp [test,h.1,h.2]⟩

end Talmud.CompetingEweAccounts
