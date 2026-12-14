import VerifiedTalmud.Catalog
/-! 82b:5. Rabbi Meir holds him liable for the damage it causes; the first flag marks his view, the second that the obstacle was left. Exempt in human court, liable by the laws of Heaven; on their view no court liability arises whatever was left. -/
namespace Talmud.BrokenJugAndFallenCamel
open Catalog

def words : List String := ["למימרא", "דסבר", "ר'", "מאיר", "נתקל", "לאו", "פושע", "הוא", "והתניא", "נשברה", "כדו", "ולא", "סילקו", "נפלה", "גמלו", "ולא", "העמידה", "רבי", "מאיר", "מחייב", "בהזיקן", "וחכמים", "אומרים", "פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים", "וקיימא", "לן", "דבנתקל", "פושע", "פליגי"]

abbrev liableInCourt (meirView leftObstacle : Bool) := meirView && leftObstacle

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 18).take 3 = ["מאיר", "מחייב", "בהזיקן"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 17).take 4 = ["רבי", "מאיר", "מחייב", "בהזיקן"]) ∧
    (liableInCourt true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 23).take 6 = ["פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים"]) ∧
    (liableInCourt false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.BrokenJugAndFallenCamel
