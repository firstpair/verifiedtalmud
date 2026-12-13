import VerifiedTalmud.Catalog
/-! Moed Katan 28b:17–18. SOURCE: Rav Yosef's appeal to the Aramaic
rendering. MODEL: parse just the two patronymics following the two
comparisons. The intervening patronymic for the aggressor is excluded. -/
namespace Talmud.LamentFathers
open Catalog

def earlier : List String := ["דאחאב", "בר", "עמרי"]
def later : List String := ["דיאשיה", "בר", "אמון"]

def parse : List String → Option (Person × Person)
  | ["דאחאב","בר","עמרי"] => some («ahab»,«omri»)
  | ["דיאשיה","בר","אמון"] => some («josiah»,«amon»)
  | _ => none

def pair (p f : Person) :=
  parse earlier = some (p,f) ∨ parse later = some (p,f)

theorem one : parse earlier = some («ahab»,«omri») := by decide
theorem two : parse later = some («josiah»,«amon») := by decide

theorem ahabPair (p : Person) : pair «ahab» p ↔ p = «omri» := by
  have h : «josiah» ≠ «ahab» := by decide
  simp only [pair,one,two,Option.some.injEq,Prod.mk.injEq]; grind

theorem josiahPair (p : Person) : pair «josiah» p ↔ p = «amon» := by
  have h : «ahab» ≠ «josiah» := by decide
  simp only [pair,one,two,Option.some.injEq,Prod.mk.injEq]; grind

theorem noCommon (p : Person) : ¬(pair «ahab» p ∧ pair «josiah» p) := by
  rw [ahabPair,josiahPair]
  rintro ⟨rfl,e⟩
  exact (by decide : «omri» ≠ «amon») e

end Talmud.LamentFathers
