import VerifiedTalmud.Catalog
/-! 17a:2–3. The flags record an opening of a handbreadth and that the person is the one carrying it. Rabbi Yannai: its width is not a handbreadth but its circumference is, and the decree on circumference is due to width. -/
namespace Talmud.OxGoadAndItsCircumference
open Catalog

def paragraph2 : List String := ["א\"ר", "עקיבא", "אני", "אתקן", "שיהו", "דברי", "חכמים", "קיימים", "שיהו", "כל", "המטלטלים", "מביאין", "את", "הטומאה", "על", "האדם", "שנושא", "אותן", "בעובי", "המרדע", "ועל", "עצמן", "בכל", "שהן", "ועל", "שאר", "אדם", "וכלים", "בפותח", "טפח"]
def paragraph3 : List String := ["וא\"ר", "ינאי", "ומרדע", "שאמרו", "אין", "בעביו", "טפח", "ויש", "בהיקפו", "טפח", "וגזרו", "על", "היקפו", "משום", "עביו"]

def words : List String := paragraph2 ++ paragraph3
abbrev toOthers (openingHandbreadth onCarrier : Bool) := onCarrier || openingHandbreadth
abbrev decreed (thicknessHandbreadth circumferenceHandbreadth : Bool) := thicknessHandbreadth || circumferenceHandbreadth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 3 = ["א\"ר", "עקיבא", "אני"]) else
  if p = «rabbi-yannai» then decide ((words.drop 30).take 3 = ["וא\"ר", "ינאי", "ומרדע"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 24).take 6 = ["ועל", "שאר", "אדם", "וכלים", "בפותח", "טפח"]) ∧
    (toOthers o false = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 34).take 6 = ["אין", "בעביו", "טפח", "ויש", "בהיקפו", "טפח"]) ∧
    (decreed false c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.OxGoadAndItsCircumference
