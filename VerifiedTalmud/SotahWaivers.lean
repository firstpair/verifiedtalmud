import VerifiedTalmud.Catalog
import VerifiedTalmud.JerusalemWaivers
/-! 4:2:2. PARALLEL The two recensions agree on the count but differ in their wording and pointing. Apply the procedural result only as a comparison. -/
namespace Talmud.SotahWaivers
open Catalog

def localText : List String := ["שְׁלֹשָׁה", "הֵן", "שֶׁאִם", "בִּקְּשׁוּ", "לִמְחוֹל", "מוֹחֲלִין", "לָהֶן", "וְאֵילּוּ", "הֵן.", "סוֹטָה", "וּבֶן", "סוֹרֵר", "וּמוֹרֶה", "וְזָקֵן", "מַמְרָא"]

def corresponding (p : Person) :=
  p = «rabbi-yoshiah» ∧ localText.take 3 = JerusalemWaivers.casesText.take 3 ∧
  localText.take 4 ≠ JerusalemWaivers.casesText.take 4

theorem count : corresponding «rabbi-yoshiah» := by
  unfold corresponding
  decide

open JerusalemWaivers in
theorem boundaries (k : Kind) (s : Stage) :
    (corresponding «rabbi-yoshiah» ∧ waive «rabbi-yoshiah» k s ∧ s ≠ .before) ↔ s = .pending := by
  rw [and_iff_right count,extension]

end Talmud.SotahWaivers
