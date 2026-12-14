import VerifiedTalmud.Catalog
/-! 2b:9. Number the days of the festival from one. Rabbi Akiva names the sixth. The sage who names the second is not identified among his namesakes here. The first flag selects the first day of Passover instead of the last day of the festival. The second marks the last prayer leader of the day. -/
namespace Talmud.RainMentionDays
open Catalog

def words : List String := ["ר'", "יהודה", "בן", "בתירה", "אומר", "בשני", "בחג", "הוא", "מזכיר", "ר'", "עקיבא", "אומר", "בששי", "בחג", "הוא", "מזכיר", "ר'", "יהודה", "משום", "ר'", "יהושע", "אומר", "העובר", "לפני", "התיבה", "ביום", "טוב", "האחרון", "של", "חג", "האחרון", "מזכיר", "הראשון", "אינו", "מזכיר", "ביום", "טוב", "ראשון", "של", "פסח", "הראשון", "מזכיר", "האחרון", "אינו", "מזכיר"]

abbrev mentions (passover last : Bool) := if passover then !last else last

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 10).take 1 = ["עקיבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 2 = ["יהודה", "משום"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 20).take 1 = ["יהושע"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 5).take 4 = ["בשני", "בחג", "הוא", "מזכיר"] ∧
     (words.drop 12).take 4 = ["בששי", "בחג", "הוא", "מזכיר"]) ∧
    (a = 2 → b = 6 → b - a = 4 ∧ a < b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 30).take 5 = ["האחרון", "מזכיר", "הראשון", "אינו", "מזכיר"] ∧
     (words.drop 40).take 5 = ["הראשון", "מזכיר", "האחרון", "אינו", "מזכיר"]) ∧
    (mentions true l = !mentions false l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RainMentionDays
