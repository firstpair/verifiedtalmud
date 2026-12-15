import VerifiedTalmud.Catalog
/-! 43a:4. Test the proposed rule only for authoritative anonymous teachings. Use Rabbi Yohanan and Reish Lakish’s denial of authority without deciding the general rule. -/
namespace Talmud.AnExceptionToAnonymousAuthority
open Catalog

def words : List String := ["וקי\"ל", "דאין", "הלכה", "כאותה", "משנה", "אמר", "ליה", "בר", "מינה", "דההיא", "דר'", "יוחנן", "ור\"ל", "דאמרי", "תרוייהו", "זו", "אינה", "משנה"]

abbrev counterexample (anonymous authoritative followed : Bool) := anonymous = true ∧ authoritative = true ∧ followed = false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["דר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 12).take 1 = ["ור\"ל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 5 = ["וקי\"ל", "דאין", "הלכה", "כאותה", "משנה"]) ∧
    (counterexample true a false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (anon f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 13).take 5 = ["דאמרי", "תרוייהו", "זו", "אינה", "משנה"]) ∧
    (¬ counterexample anon false f) := by
  refine ⟨by decide, ?_⟩
  cases anon <;> cases f <;> decide

end Talmud.AnExceptionToAnonymousAuthority
