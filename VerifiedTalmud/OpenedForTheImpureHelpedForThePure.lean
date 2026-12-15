import VerifiedTalmud.Catalog
/-! 38b:16. The flags mark someone who comes and his aim to defile himself. Reading “He scorns the scorners”, Reish Lakish says the way is opened for him, but nothing more. The flags mark someone who comes and his aim to purify himself. “To the humble He gives grace”: he is helped. The school of Rabbi Yishmael compares it to a seller of naphtha and balsam. -/
namespace Talmud.OpenedForTheImpureHelpedForThePure
open Catalog

def words : List String := ["אמר", "ריש", "לקיש", "מאי", "דכתיב", "(משלי", "ג,", "לד)", "אם", "ללצים", "הוא", "יליץ", "ולענוים", "יתן", "חן", "בא", "לטמא", "פותחין", "לו", "בא", "לטהר", "מסייעין", "אותו", "תנא", "דבי", "רבי", "ישמעאל", "משל", "לאדם", "שהיה", "מוכר", "נפט", "ואפרסמון"]

abbrev doorOpened (comes toDefile : Bool) := comes && toDefile
abbrev assisted (comes toPurify : Bool) := comes && toPurify

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 25).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (c d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 15).take 4 = ["בא", "לטמא", "פותחין", "לו"]) ∧
    (doorOpened true true = true ∧ doorOpened false d = false ∧ doorOpened c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

theorem consequence (c p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 19).take 4 = ["בא", "לטהר", "מסייעין", "אותו"]) ∧
    (assisted true true = true ∧ assisted false p = false ∧ assisted c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

end Talmud.OpenedForTheImpureHelpedForThePure
