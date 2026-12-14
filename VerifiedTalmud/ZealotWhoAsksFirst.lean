import VerifiedTalmud.Catalog
/-! 82a:9–10. Rav Ḥisda and Rabbi Yoḥanan both say he is not instructed. Yes; and had Zimri turned and killed him, Zimri would not be liable, since Pinehas was a pursuer. -/
namespace Talmud.ZealotWhoAsksFirst
open Catalog

def paragraph9 : List String := ["א\"ר", "חסדא", "הבא", "לימלך", "אין", "מורין", "לו", "איתמר", "נמי", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "הבא", "לימלך", "אין", "מורין", "לו"]
def paragraph10 : List String := ["ולא", "עוד", "אלא", "שאם", "פירש", "זמרי", "והרגו", "פנחס", "נהרג", "עליו", "נהפך", "זמרי", "והרגו", "לפנחס", "אין", "נהרג", "עליו", "שהרי", "רודף", "הוא"]

def words : List String := paragraph9 ++ paragraph10
abbrev instructed (duringAct askedTheCourt : Bool) := duringAct && !askedTheCourt
abbrev liableForKilling (killed afterSeparation : Bool) := killed && afterSeparation

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 1 = ["חסדא"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 10).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 1 = ["יוחנן"]) else
  if p = «zimri» then decide ((words.drop 26).take 1 = ["זמרי"]) else
  if p = «pinchas» then decide ((words.drop 28).take 1 = ["פנחס"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «zimri» = true ∧
     inPassage «pinchas» = true ∧
     (words.drop 2).take 5 = ["הבא", "לימלך", "אין", "מורין", "לו"]) ∧
    (instructed d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «zimri» = true ∧
     inPassage «pinchas» = true ∧
     (words.drop 24).take 7 = ["שאם", "פירש", "זמרי", "והרגו", "פנחס", "נהרג", "עליו"]) ∧
    (liableForKilling true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ZealotWhoAsksFirst
