import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 8b:2-4. Rabbi Yohanan orders the four hardships in Jeremiah, with captivity last.
MODEL: Use increasing ordinal ranks for death, sword, famine and captivity. Integer gaps measure order only, not amounts of suffering.
-/
namespace Talmud.CaptivitySeverityChain
open Catalog

def test (v : Person) (d s f c : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (d<s ∧ s<f ∧ f<c)

def attribution2 : List String := ["אמר", "ליה", "רבא", "לרבה", "בר", "מרי", "מנא", "הא", "מילתא", "דאמור", "רבנן", "דפדיון", "שבוים", "מצוה", "רבה", "היא", "א\"ל", "דכתיב", "(ירמיהו", "טו,", "ב)", "והיה", "כי", "יאמרו", "אליך", "אנה", "נצא", "ואמרת", "אליהם", "כה", "אמר", "ה'", "אשר", "למות", "למות", "ואשר", "לחרב", "לחרב", "ואשר", "לרעב", "לרעב", "ואשר", "לשבי", "לשבי", "ואמר", "רבי", "יוחנן", "כל", "המאוחר", "בפסוק", "זה", "קשה", "מחבירו"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution2.drop 2).take 1 = ["רבא"]) else
  if p = «rabbah-b-mari» then decide ((attribution2.drop 3).take 3 = ["לרבה", "בר", "מרי"]) else
  if p = «jeremiah» then decide ((attribution2.drop 18).take 1 = ["(ירמיהו"]) else
  false

theorem criterion (d s f c : Nat) (h : test «rabbi-yochanan-b-napacha» d s f c) :
    (participant «rava» = true ∧
     participant «rabbah-b-mari» = true ∧
     participant «jeremiah» = true) ∧
    (3≤c-d ∧ 2≤c-s ∧ 1≤c-f) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (d s f c : Nat) (h : test «rabbi-yochanan-b-napacha» d s f c) :
    (participant «rava» = true ∧
     participant «rabbah-b-mari» = true ∧
     participant «jeremiah» = true) ∧
    (c-d=3 ↔ s=d+1 ∧ f=s+1 ∧ c=f+1) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.CaptivitySeverityChain
