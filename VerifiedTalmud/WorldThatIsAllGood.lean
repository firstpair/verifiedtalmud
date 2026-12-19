import VerifiedTalmud.Catalog
/-! 39b:8. Two long-life mitzvot. The world that is all good. -/
namespace Talmud.WorldThatIsAllGood
open Catalog

def words : List String := ["הרי", "שאמר", "לו", "אביו", "עלה", "לבירה", "והבא", "לי", "גוזלות", "ועלה", "לבירה", "ושלח", "את", "האם", "ונטל", "את", "הבנים", "ובחזירתו", "נפל", "ומת", "היכן", "טובת", "ימיו", "של", "זה", "והיכן", "אריכות", "ימיו", "של", "זה", "אלא", "למען", "ייטב", "לך", "לעולם", "שכולו", "טוב", "ולמען", "יאריכון", "ימיך", "לעולם", "שכולו", "ארוך"]

abbrev worldToCome3785 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 9 = ["הרי", "שאמר", "לו", "אביו", "עלה", "לבירה", "והבא", "לי", "גוזלות"]) ∧
    (worldToCome3785 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 7 = ["אלא", "למען", "ייטב", "לך", "לעולם", "שכולו", "טוב"]) ∧
    (worldToCome3785 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WorldThatIsAllGood
