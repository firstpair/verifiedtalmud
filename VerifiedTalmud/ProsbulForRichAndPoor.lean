import VerifiedTalmud.Catalog
/-! 37a:1. The first flag marks the wealthy, the second the poor. Bulei are the wealthy, as Rav Yosef taught (the councillors of Judah), and butei the poor; the enactment serves both, lenders and borrowers. The first flag marks a prosbul, the second the Sabbatical year. Rava asked a foreigner what the word means and was told an arrangement of the matter: with it a debt is still collectible after the Sabbatical year. -/
namespace Talmud.ProsbulForRichAndPoor
open Catalog

def words : List String := ["בולי", "אלו", "עשירים", "דכתיב", "(ויקרא", "כו,", "יט)", "ושברתי", "את", "גאון", "עוזכם", "ותני", "רב", "יוסף", "אלו", "בולאות", "שביהודה", "בוטי", "אלו", "העניים", "דכתיב", "(דברים", "טו,", "ח)", "העבט", "תעביטנו", "אמר", "ליה", "רבא", "ללעוזא", "מאי", "פרוסבול", "א\"ל", "פורסא", "דמילתא"]

abbrev benefits (wealthy poor : Bool) := wealthy && poor
abbrev collectible (prosbul sabbatical : Bool) := !sabbatical || prosbul

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 12).take 2 = ["רב", "יוסף"]) else
  if p = «rava» then decide ((words.drop 26).take 3 = ["אמר", "ליה", "רבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 6 = ["ותני", "רב", "יוסף", "אלו", "בולאות", "שביהודה"]) ∧
    (benefits true true = true ∧ benefits true false = false ∧ benefits false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 30).take 2 = ["מאי", "פרוסבול"]) ∧
    (collectible true true = true ∧ collectible false true = false ∧ collectible p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ProsbulForRichAndPoor
