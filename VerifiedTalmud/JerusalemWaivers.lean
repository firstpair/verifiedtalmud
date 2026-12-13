import VerifiedTalmud.Catalog
/-! 8:6:2–5. EXPLANATION Contrast the first two procedural windows. The elder’s case concerns a different limit, restoration to office. -/
namespace Talmud.JerusalemWaivers
open Catalog

def casesText : List String := ["שְׁלֹשָׁה", "הֵן", "שֶׁאִם", "בִּיקְשׁוּ", "לִמְחוֹל", "מוֹחֲלִין.", "וְאֵילּוּ", "הֵן.", "סוֹטָה", "וּבֵן", "סוּרֵר", "וּמוֹרֶה", "וְזָקֵן", "מַמְרֵא"]

inductive Kind where | wife | son deriving DecidableEq
inductive Stage where | before | pending | done deriving DecidableEq
abbrev waive (p : Person) (k : Kind) (s : Stage) :=
  p = «rabbi-yoshiah» ∧ match k with
  | .wife => s = .before ∨ s = .pending
  | .son => s ≠ .done

theorem parallel (s : Stage) : waive «rabbi-yoshiah» .wife s ↔ waive «rabbi-yoshiah» .son s := by
  cases s <;> decide

theorem extension (k : Kind) (s : Stage) :
    (waive «rabbi-yoshiah» k s ∧ s ≠ .before) ↔ s = .pending := by
  cases k <;> cases s <;> decide

end Talmud.JerusalemWaivers
