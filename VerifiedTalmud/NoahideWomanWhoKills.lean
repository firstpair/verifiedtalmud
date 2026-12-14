import VerifiedTalmud.Catalog
/-! 57b:8–9. A true flag marks a son; a false flag a woman of the household. Justice is assigned to the sons and charity to the household, which here is taken to include everyone. The first flag records a killing; the second that the killer is a woman. The words “in any case” make the second flag irrelevant. -/
namespace Talmud.NoahideWomanWhoKills
open Catalog

def paragraph8 : List String := ["הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "בניו", "לדין", "ביתו", "לצדקה"]
def paragraph9 : List String := ["אמר", "ליה", "רב", "אויא", "סבא", "לרב", "פפא", "אימא", "בת", "נח", "שהרגה", "לא", "תיהרג", "מיד", "איש", "ולא", "מיד", "אשה", "כתיב", "אמר", "ליה", "הכי", "אמר", "רב", "יהודה", "שופך", "דם", "האדם", "מכל", "מקום"]

def words : List String := paragraph8 ++ paragraph9
abbrev chargedWithJustice (son : Bool) := son
abbrev chargedWithCharity (son : Bool) := son || !son
abbrev executed (kills woman : Bool) := kills

def inPassage (p : Person) : Bool :=
  if p = «rav-aviya-the-elder» then decide ((words.drop 13).take 2 = ["אויא", "סבא"]) else
  if p = «rav-pappa» then decide ((words.drop 15).take 2 = ["לרב", "פפא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 33).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-aviya-the-elder» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 4 = ["בניו", "לדין", "ביתו", "לצדקה"]) ∧
    ((chargedWithJustice s = true ↔ s = true) ∧ chargedWithCharity s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (k w : Bool) :
    (inPassage «rav-aviya-the-elder» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 35).take 5 = ["שופך", "דם", "האדם", "מכל", "מקום"]) ∧
    (executed k w = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases w <;> decide

end Talmud.NoahideWomanWhoKills
