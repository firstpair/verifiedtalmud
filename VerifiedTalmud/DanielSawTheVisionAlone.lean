import VerifiedTalmud.Catalog
/-! 93b:18. The first flag marks Daniel, the second the men with him. Daniel saw it alone; the men did not. The first flag marks that he saw alone, the second that the men with him were prophets. Rabbi Yirmeya, or Rabbi Ḥiyya bar Abba, says they were Haggai, Zechariah and Malachi, so Daniel was greater than prophets. -/
namespace Talmud.DanielSawTheVisionAlone
open Catalog

def words : List String := ["ומנלן", "דגדול", "ממנו", "דכתיב", "(דניאל", "י,", "ז)", "וראיתי", "אני", "דניאל", "לבדי", "את", "המראה", "והאנשים", "אשר", "היו", "עמי", "לא", "ראו", "את", "המראה", "אבל", "חרדה", "גדולה", "נפלה", "עליהם", "ויברחו", "בהחבא", "והאנשים", "אשר", "היו", "עמי", "לא", "ראו", "את", "המראה", "ומאן", "נינהו", "אנשים", "אמר", "רבי", "ירמיה", "ואיתימא", "ר'", "חייא", "בר", "אבא", "זה", "חגי", "זכריה", "ומלאכי"]

abbrev sawVision (daniel prophet : Bool) : Bool := daniel && !prophet
abbrev greater (sawAlone companionsProphets : Bool) : Bool := sawAlone && companionsProphets

def inPassage (p : Person) : Bool :=
  if p = «daniel» then decide ((words.drop 9).take 1 = ["דניאל"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 41).take 1 = ["ירמיה"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 44).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «haggai» then decide ((words.drop 48).take 1 = ["חגי"]) else
  if p = «zechariah» then decide ((words.drop 49).take 1 = ["זכריה"]) else
  if p = «malachi» then decide ((words.drop 50).take 1 = ["ומלאכי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «daniel» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «haggai» = true ∧
     inPassage «zechariah» = true ∧
     inPassage «malachi» = true ∧
     (words.drop 7).take 6 = ["וראיתי", "אני", "דניאל", "לבדי", "את", "המראה"]) ∧
    (sawVision true false = true ∧ sawVision d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Bool) :
    (inPassage «daniel» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «haggai» = true ∧
     inPassage «zechariah» = true ∧
     inPassage «malachi» = true ∧
     (words.drop 47).take 4 = ["זה", "חגי", "זכריה", "ומלאכי"]) ∧
    (greater true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DanielSawTheVisionAlone
