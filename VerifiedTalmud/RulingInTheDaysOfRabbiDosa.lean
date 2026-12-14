import VerifiedTalmud.Catalog
/-! 16a:3. The first flag marks a great sage, the second a ruling against the accepted view: the rival wife of a daughter was permitted to the brothers in his days. The first flag records sight, the second the wish to come. His eyes had dimmed. -/
namespace Talmud.RulingInTheDaysOfRabbiDosa
open Catalog

def words : List String := ["גופא", "בימי", "רבי", "דוסא", "בן", "הרכינס", "התירו", "צרת", "הבת", "לאחין", "והיה", "הדבר", "קשה", "לחכמים", "מפני", "שחכם", "גדול", "היה", "ועיניו", "קמו", "מלבא", "לבית", "המדרש"]

abbrev troubling (greatSage contraryRuling : Bool) := greatSage && contraryRuling
abbrev comesToStudyHall (canSee wishes : Bool) := canSee && wishes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa-b-harkinas» then decide ((words.drop 2).take 4 = ["רבי", "דוסא", "בן", "הרכינס"]) else
  false

theorem textualCase (g c : Bool) :
    (inPassage «rabbi-dosa-b-harkinas» = true ∧
     (words.drop 10).take 8 = ["והיה", "הדבר", "קשה", "לחכמים", "מפני", "שחכם", "גדול", "היה"]) ∧
    (troubling g c = true ↔ (g = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases c <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-dosa-b-harkinas» = true ∧
     (words.drop 18).take 5 = ["ועיניו", "קמו", "מלבא", "לבית", "המדרש"]) ∧
    (comesToStudyHall false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RulingInTheDaysOfRabbiDosa
