import VerifiedTalmud.Catalog
/-! 110a:7–8. Punishment 1 is leprosy, 2 a snake bite. The flags say the person disputes the reign of the house of David and that he perpetuates a dispute. Rav Ashi learns leprosy from “to him” in the verse about Moses’ hand. A snake should bite him, learned from Adonijah’s sacrifice by the stone of Zoḥelet. The speaker, Rabbi Yosei, may be the tanna or an amora and is not linked. -/
namespace Talmud.PunishmentForPerpetuatingDispute
open Catalog

def paragraph7 : List String := ["רב", "אשי", "אמר", "ראוי", "ליצטרע", "כתיב", "הכא", "ביד", "משה", "לו", "וכתיב", "התם", "(שמות", "ד,", "ו)", "ויאמר", "ה'", "לו", "עוד", "הבא", "נא", "ידך", "בחיקך"]
def paragraph8 : List String := ["אמר", "ר'", "יוסי", "כל", "החולק", "על", "מלכות", "בית", "דוד", "ראוי", "להכישו", "נחש", "כתיב", "הכא", "(מלכים", "א", "א,", "ט)", "ויזבח", "אדוניהו", "צאן", "ובקר", "ומריא", "עם", "אבן", "הזוחלת", "וכתיב", "התם", "(דברים", "לב,", "כד)", "עם", "חמת", "זוחלי", "עפר"]

def words : List String := paragraph7 ++ paragraph8
abbrev fitPunishment (disputesDavid perpetuatesDispute : Bool) : Nat := if disputesDavid then 2 else if perpetuatesDispute then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 4 = ["רב", "אשי", "אמר", "ראוי"]) else
  if p = «moses» then decide ((words.drop 7).take 3 = ["ביד", "משה", "לו"]) else
  if p = «adoniah» then decide ((words.drop 41).take 2 = ["ויזבח", "אדוניהו"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «moses» = true ∧
     inPassage «adoniah» = true ∧
     (words.drop 3).take 2 = ["ראוי", "ליצטרע"]) ∧
    (fitPunishment false true = 1 ∧ fitPunishment false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «moses» = true ∧
     inPassage «adoniah» = true ∧
     (words.drop 32).take 3 = ["ראוי", "להכישו", "נחש"]) ∧
    (fitPunishment true true = 2 ∧ fitPunishment true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PunishmentForPerpetuatingDispute
