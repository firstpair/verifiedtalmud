import VerifiedTalmud.Catalog
/-! 132a:15. Continue Reish Lakish’s challenge to Rabbi Yohanan at 132a:14. Model the objection as requiring distinct textual grounds for daylight and overriding Shabbat. Genesis may supply daylight. This is the limitation posited by the challenge. It is not a general limit on scriptural interpretation. -/
namespace Talmud.TheOtherSourceForDaylightOnTheEighthDay
open Catalog

def words : List String := ["האי", "נמי", "מיבעי", "ליה", "ביום", "ולא", "בלילה", "ההוא", "מבן", "שמנת", "ימים", "נפקא"]

abbrev readings1598 (genesis levDay levSabbath : Bool) := (genesis || levDay) && levSabbath && !(levDay && levSabbath)
def inPassage (p : Person) : Bool := [«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»].contains p

theorem textualCase (g d s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 7 = ["האי", "נמי", "מיבעי", "ליה", "ביום", "ולא", "בלילה"] ∧
     (words.drop 7).take 5 = ["ההוא", "מבן", "שמנת", "ימים", "נפקא"]) ∧
    (readings1598 g d s = true ↔ g = true ∧ d = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases d <;> cases s <;> decide

theorem consequence (d s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 5 = ["ההוא", "מבן", "שמנת", "ימים", "נפקא"]) ∧
    (readings1598 false d s = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

end Talmud.TheOtherSourceForDaylightOnTheEighthDay
