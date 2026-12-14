import VerifiedTalmud.Catalog
/-! 103b:16–17. A true flag marks a small belt, a false flag a reed. Rav Yehuda son of Rabbi Ḥiyya is identified with Yehuda the son of Rabbi Ḥiyya. The first flag says the piece is at least three by three fingerbreadths. The second says it sits where garments are worn. -/
namespace Talmud.SmallBeltInterposes
open Catalog

def paragraph16 : List String := ["לישנא", "אחרינא", "אמרי", "לה", "אמר", "רב", "יהודה", "בריה", "דרבי", "חייא", "לא", "שנו", "אלא", "גמי", "אבל", "צלצול", "קטן", "חוצץ"]
def paragraph17 : List String := ["ורבי", "יוחנן", "אמר", "לא", "אמרו", "חציצה", "בפחות", "משלש", "על", "שלש", "אלא", "במקום", "בגדים", "אבל", "שלא", "במקום", "בגדים"]

def words : List String := paragraph16 ++ paragraph17
abbrev interposesByKind (smallBelt : Bool) := smallBelt
abbrev interposesBySize (threeByThree atGarmentPlace : Bool) := threeByThree || atGarmentPlace

def inPassage (p : Person) : Bool :=
  if p = «yehudah-b-hiyya» then decide ((words.drop 5).take 5 = ["רב", "יהודה", "בריה", "דרבי", "חייא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «yehudah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 8 = ["לא", "שנו", "אלא", "גמי", "אבל", "צלצול", "קטן", "חוצץ"]) ∧
    (interposesByKind b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (g : Bool) :
    (inPassage «yehudah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 10 = ["לא", "אמרו", "חציצה", "בפחות", "משלש", "על", "שלש", "אלא", "במקום", "בגדים"]) ∧
    (interposesBySize false g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.SmallBeltInterposes
