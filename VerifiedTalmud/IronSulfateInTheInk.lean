import VerifiedTalmud.Catalog
/-! 13a:8–9. The first flag marks Rabbi Akiva (false marks Rabbi Yishmael); the second selects the baraita’s version. In the baraita it is Rabbi Akiva who prohibited it. With the second flag false the roles are reversed: Rabbi Akiva said nothing and Rabbi Yishmael warned the scribe. The Gemara raises this as a contradiction. -/
namespace Talmud.IronSulfateInTheInk
open Catalog

def paragraph8 : List String := ["דתניא", "אמר", "ר\"מ", "כשהייתי", "אצל", "ר'", "ישמעאל", "הייתי", "מטיל", "קנקנתום", "לתוך", "הדיו", "ולא", "אמר", "לי", "דבר", "כשבאתי", "אצל", "רבי", "עקיבא", "אסרה", "עלי"]
def paragraph9 : List String := ["איני", "והאמר", "רב", "יהודה", "אמר", "שמואל", "משום", "ר'", "מאיר", "כשהייתי", "לומד", "אצל", "ר'", "עקיבא", "הייתי", "מטיל", "קנקנתום", "לתוך", "הדיו", "ולא", "אמר", "לי", "דבר", "וכשבאתי", "אצל", "ר'", "ישמעאל", "אמר", "לי", "בני", "מה", "מלאכתך", "אמרתי", "לו", "לבלר", "אני", "אמר", "לי", "בני", "הוי", "זהיר", "במלאכתך", "שמלאכתך", "מלאכת", "שמים", "היא", "שמא", "אתה", "מחסר", "אות", "אחת", "או", "מייתר", "אות", "אחת", "נמצאת", "מחריב", "את", "כל", "העולם", "כולו"]

def words : List String := paragraph8 ++ paragraph9
abbrev objected (akiva baraitaVersion : Bool) := akiva == baraitaVersion

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 30).take 3 = ["מאיר", "כשהייתי", "לומד"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 6).take 3 = ["ישמעאל", "הייתי", "מטיל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 17).take 4 = ["אצל", "רבי", "עקיבא", "אסרה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 24).take 4 = ["רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 26).take 3 = ["אמר", "שמואל", "משום"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 6 = ["כשבאתי", "אצל", "רבי", "עקיבא", "אסרה", "עלי"]) ∧
    (objected a true = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 68).take 9 = ["שמא", "אתה", "מחסר", "אות", "אחת", "או", "מייתר", "אות", "אחת"]) ∧
    (objected a false = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.IronSulfateInTheInk
