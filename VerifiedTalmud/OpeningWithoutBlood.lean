import VerifiedTalmud.Catalog
/-! 21a:19. Whether the womb can open without blood. The first flag marks the view that it can, the second a miscarriage; on that view the opening alone does not make her impure. She had hard labor two days and miscarried on the third. The model adds one day to the two days of hard labor. -/
namespace Talmud.OpeningWithoutBlood
open Catalog

def words : List String := ["אלא", "אמר", "רב", "נחמן", "בר", "יצחק", "באפשר", "לפתיחת", "הקבר", "בלא", "דם", "קמיפלגי", "ובפלוגתא", "דהני", "תנאי", "דתניא", "קשתה", "שנים", "ולשלישי", "הפילה", "ואינה", "יודעת", "מה", "הפילה"]

abbrev impure (openingWithoutBlood miscarried : Bool) : Bool := miscarried && !openingWithoutBlood
abbrev laborDays (hard extra : Nat) : Nat := hard + extra

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 6).take 6 = ["באפשר", "לפתיחת", "הקבר", "בלא", "דם", "קמיפלגי"]) ∧
    (impure true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 16).take 4 = ["קשתה", "שנים", "ולשלישי", "הפילה"]) ∧
    (laborDays 2 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OpeningWithoutBlood
