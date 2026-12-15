import VerifiedTalmud.Catalog
/-! 66a:8. The baraita Abaye cites as proof tells that King Yannai went to Koḥalit in the wilderness and conquered sixty towns there. The first flag marks those building the Temple, the second those commemorating them. The fathers ate salted greens while building; Yannai’s company ate them in their memory. -/
namespace Talmud.YannaiSaltedGreensOnGoldTables
open Catalog

def words : List String := ["ואמר", "אביי", "מנא", "אמינא", "לה", "דתניא", "מעשה", "בינאי", "המלך", "שהלך", "לכוחלית", "שבמדבר", "וכיבש", "שם", "ששים", "כרכים", "ובחזרתו", "היה", "שמח", "שמחה", "גדולה", "וקרא", "לכל", "חכמי", "ישראל", "אמר", "להם", "אבותינו", "היו", "אוכלים", "מלוחים", "בזמן", "שהיו", "עסוקים", "בבנין", "בית", "המקדש", "אף", "אנו", "נאכל", "מלוחים", "זכר", "לאבותינו", "והעלו", "מלוחים", "על", "שולחנות", "של", "זהב", "ואכלו"]

abbrev conquered (cities : Nat) : Nat := cities
abbrev eatsSaltedGreens (building commemorate : Bool) : Bool := building || commemorate

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["ואמר", "אביי"]) else
  if p = «yannai» then decide ((words.drop 7).take 2 = ["בינאי", "המלך"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «yannai» = true ∧
     (words.drop 12).take 4 = ["וכיבש", "שם", "ששים", "כרכים"]) ∧
    (conquered 60 = 60 ∧ conquered 60 ≠ 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «yannai» = true ∧
     (words.drop 37).take 6 = ["אף", "אנו", "נאכל", "מלוחים", "זכר", "לאבותינו"]) ∧
    (eatsSaltedGreens true false = true ∧ eatsSaltedGreens false true = true ∧ eatsSaltedGreens false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YannaiSaltedGreensOnGoldTables
