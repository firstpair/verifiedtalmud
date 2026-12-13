import VerifiedTalmud.Catalog
/-! 4:9:2. Keep the editorial addition for black distinct from the unbracketed requirement of a square. -/
namespace Talmud.SquareTradition
open Catalog

def text : List String := ["הלכה:", "תַּנָּה", "רִבִּי", "יוֹסֵי", "בֶּן", "בֵּבַי.", "תַּפִילִּין", "מְרוּבָּעוֹת", "[שְׁחוֹרוֹת]", "הֲלָכָה", "לְמֹשֶׁה", "מִסִּינַי."]

def origin := if text[10]? = some "לְמֹשֶׁה" then some «moses» else none
def meets (p : Person) (supplied square black : Bool) :=
  origin = some p ∧ square = true ∧ (supplied = true → black = true)
theorem wording : origin = some «moses» ∧ text[8]? = some "[שְׁחוֹרוֹת]" := by decide
theorem sensitive (s b : Bool) : (meets «moses» false s b ∧ ¬ meets «moses» true s b) ↔
    s = true ∧ b = false := by
  cases s <;> cases b <;> simp [meets,wording.1]
theorem shape (b t : Bool) : ¬ meets «moses» t false b := by simp [meets]

end Talmud.SquareTradition
