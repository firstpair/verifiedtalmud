import VerifiedTalmud.Catalog
/-! 4:2:1. Access for a retained pit or one sold separately. The reservation clause concerns retention only. -/
namespace Talmud.PitRightOfWay
open Catalog

def exceptionClause : List String := ["וּמוֹדֶה", "רִבִּי", "עֲקִיבָה", "בִּזְמַן", "שֶׁאָמַר", "לוֹ", "חוּץ", "מֵאֵילּוּ", "שֶׁאֵינוֹ", "צָרִיךְ", "לִיקַּח", "לוֹ", "דֶּרֶךְ."]

def purchase (t : Option Person) (sold reserved : Prop) :=
  if t = some «rabbi-akiva» then ¬ sold ∧ ¬ reserved else sold

theorem reverse (s : Prop) : purchase (some «rabbi-akiva») s False ↔ ¬ purchase none s False := by
  simp [purchase]

theorem reservation (s r : Prop) : (purchase (some «rabbi-akiva») s r ↔ purchase none s r) ↔ ¬ s ∧ r := by
  simp [purchase]
  grind

theorem textLink : exceptionClause.take 3 = ["וּמוֹדֶה", "רִבִּי", "עֲקִיבָה"] := by decide

end Talmud.PitRightOfWay
