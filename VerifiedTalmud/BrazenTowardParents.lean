import VerifiedTalmud.Catalog
/-! 64b:1–3. The first flag marks a vow between a man and his parents and the second that he has already been brazen toward them. Rabbi Eliezer is ben Hyrcanus, to whom the mishna’s concession refers. The first flag marks that the vow requires a sage and the second a vow concerning parents. Every vow needs a sage, so here too the opening is allowed. -/
namespace Talmud.BrazenTowardParents
open Catalog

def paragraph1 : List String := ["ורבא", "אמר", "א\"כ", "אין", "נדרים", "נשאלין", "לחכם"]
def paragraph2 : List String := ["תנן", "ומודין", "חכמים", "לרבי", "אליעזר", "בדבר", "שבינו", "לבין", "אביו", "ואמו", "שפותחים", "לו", "בכבוד", "אביו", "ואמו", "בשלמא", "לאביי", "דאמר", "אם", "כן", "אין", "נדרים", "ניתרין", "הכא", "כיון", "דאיחצף", "ליה", "הא", "איחצף", "ליה"]
def paragraph3 : List String := ["אלא", "לרבא", "דאמר", "אם", "כן", "אין", "נדרים", "נשאלין", "לחכם", "הכא", "אמאי", "פותחין", "אמרי", "כיון", "דכל", "נדרי", "לא", "סגיא", "להון", "דלאו", "חכם", "הכא", "נמי", "פותחין:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev abayeOpens (parentsMatter brazen : Bool) := parentsMatter && brazen
abbrev ravaOpens (needsSage parentsMatter : Bool) := needsSage || parentsMatter

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["ורבא", "אמר"]) else
  if p = «abaye» then decide ((words.drop 23).take 1 = ["לאביי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 10).take 2 = ["לרבי", "אליעזר"]) else
  false

theorem textualCase (p b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 30).take 7 = ["הכא", "כיון", "דאיחצף", "ליה", "הא", "איחצף", "ליה"]) ∧
    (abayeOpens p b = true ↔ p = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 50).take 11 = ["כיון", "דכל", "נדרי", "לא", "סגיא", "להון", "דלאו", "חכם", "הכא", "נמי", "פותחין:"]) ∧
    (ravaOpens true p = true ∧ (ravaOpens false p = true ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BrazenTowardParents
