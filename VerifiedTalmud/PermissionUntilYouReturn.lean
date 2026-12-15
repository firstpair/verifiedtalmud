import VerifiedTalmud.Catalog
/-! 5b:11. The flags mark a conditional grant and the student’s return. Rabbi Yoḥanan tells Rav Shemen he has permission until he comes back, so a conditional grant lapses on return. Rav Shemen is taken as rav-shemen-bar-abba. Rabbi Yoḥanan grants it to Rav Shemen, showing a conditional grant is effective. -/
namespace Talmud.PermissionUntilYouReturn
open Catalog

def words : List String := ["פשיטא", "לפלגא", "הא", "קאמר", "דמהני", "על", "תנאי", "מאי", "תא", "שמע", "דאמר", "ליה", "רבי", "יוחנן", "לרב", "שמן", "הרי", "אתה", "ברשותינו", "עד", "שתבא", "אצלנו"]

abbrev permitted (conditional returned : Bool) : Bool := !conditional || !returned
abbrev grantor : Person := «rabbi-yochanan-b-napacha»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 2 = ["רבי", "יוחנן"]) else
  if p = «rav-shemen-bar-abba» then decide ((words.drop 14).take 2 = ["לרב", "שמן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shemen-bar-abba» = true ∧
     (words.drop 16).take 6 = ["הרי", "אתה", "ברשותינו", "עד", "שתבא", "אצלנו"]) ∧
    (permitted true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shemen-bar-abba» = true ∧
     (words.drop 10).take 6 = ["דאמר", "ליה", "רבי", "יוחנן", "לרב", "שמן"]) ∧
    (grantor = «rabbi-yochanan-b-napacha» ∧ permitted true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PermissionUntilYouReturn
