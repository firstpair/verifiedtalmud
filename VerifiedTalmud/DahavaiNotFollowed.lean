import VerifiedTalmud.Catalog
/-! 20b:4. Count one for each of salted, roasted, cooked and stewed. A true flag denotes following Yoḥanan ben Dahavai. Rabbi Yoḥanan reports that the Sages did not. -/
namespace Talmud.DahavaiNotFollowed
open Catalog

def words : List String := ["אמר", "רבי", "יוחנן", "זו", "דברי", "יוחנן", "בן", "דהבאי", "אבל", "אמרו", "חכמים", "אין", "הלכה", "כיוחנן", "בן", "דהבאי", "אלא", "כל", "מה", "שאדם", "רוצה", "לעשות", "באשתו", "עושה", "משל", "לבשר", "הבא", "מבית", "הטבח", "רצה", "לאוכלו", "במלח", "אוכלו", "צלי", "אוכלו", "מבושל", "אוכלו", "שלוק", "אוכלו", "וכן", "דג", "הבא", "מבית", "הצייד"]

abbrev permitted (followsDahavai : Bool) := !followsDahavai

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «yohanan-b-dahavai» then decide ((words.drop 5).take 3 = ["יוחנן", "בן", "דהבאי"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yohanan-b-dahavai» = true ∧
     (words.drop 31).take 8 = ["במלח", "אוכלו", "צלי", "אוכלו", "מבושל", "אוכלו", "שלוק", "אוכלו"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yohanan-b-dahavai» = true ∧
     (words.drop 11).take 5 = ["אין", "הלכה", "כיוחנן", "בן", "דהבאי"]) ∧
    (permitted f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.DahavaiNotFollowed
