import VerifiedTalmud.Catalog
/-! 24a:5. Two pairs of speakers on mentioning Hanukkah in the additional prayer. -/
namespace Talmud.FourPrayerReports
open Catalog

def words : List String := ["רב", "הונא", "ורב", "יהודה", "דאמרי", "תרוייהו", "אינו", "מזכיר", "רב", "נחמן", "ורבי", "יוחנן", "דאמרי", "תרוייהו", "מזכיר"]

def speakers (yes : Bool) := if yes then [«rav-nachman-b-yaakov»,«rabbi-yochanan-b-napacha»] else [«rav-huna»,«rav-yehudah-b-yechezkel»]
theorem votes : (speakers true).length = (speakers false).length ∧
    (speakers true ++ speakers false).Nodup ∧ «rav-huna» ∈ speakers false ∧ «rav-yehudah-b-yechezkel» ∈ speakers false ∧
    «rav-nachman-b-yaakov» ∈ speakers true ∧ «rabbi-yochanan-b-napacha» ∈ speakers true := by decide
theorem disjoint (p : Person) (a b : Bool) (h : p ∈ speakers a) (k : p ∈ speakers b) : a = b := by
  have no : ∀ x ∈ speakers true, x ∉ speakers false := by decide
  cases a <;> cases b <;> first | rfl | exact (no _ h k).elim | exact (no _ k h).elim
theorem text : words[6]? = some "אינו" ∧ words[7]? = words[14]? ∧
    «rav-huna» ∈ speakers false ∧ «rabbi-yochanan-b-napacha» ∈ speakers true := by decide

end Talmud.FourPrayerReports
