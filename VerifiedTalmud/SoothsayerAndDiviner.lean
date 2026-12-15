import VerifiedTalmud.Catalog
/-! 65b:19–20. Definition 1 is Rabbi Shimon’s (passing seven kinds over the eye), 2 Rabbi Akiva’s (calculating auspicious times), 0 the Sages’ (deceiving the eyes). Rabbi Shimon of the baraita is taken as Rabbi Shimon bar Yoḥai. Three personal signs (his bread fell, his staff fell, his son calls him from behind) and four from animals (a raven calls, a deer blocks the way, a snake on his right, a fox on his left): seven. -/
namespace Talmud.SoothsayerAndDiviner
open Catalog

def paragraph19 : List String := ["תנו", "רבנן", "מעונן", "ר'", "שמעון", "אומר", "זה", "המעביר", "שבעה", "מיני", "זכור", "על", "העין", "וחכ\"א", "זה", "האוחז", "את", "העינים", "ר\"ע", "אומר", "זה", "המחשב", "עתים", "ושעות", "ואומר", "היום", "יפה", "לצאת", "למחר", "יפה", "ליקח", "לימודי", "ערבי", "שביעיות", "חיטין", "יפות", "עיקורי", "קטניות", "מהיות", "רעות"]
def paragraph20 : List String := ["תנו", "רבנן", "מנחש", "זה", "האומר", "פתו", "נפלה", "מפיו", "מקלו", "נפלה", "מידו", "בנו", "קורא", "לו", "מאחריו", "עורב", "קורא", "לו", "צבי", "הפסיקו", "בדרך", "נחש", "מימינו", "ושועל", "משמאלו"]

def words : List String := paragraph19 ++ paragraph20
abbrev definitionBy (p : Person) : Nat := if p = «shimon-bar-yochai» then 1 else if p = «rabbi-akiva» then 2 else 0
abbrev omens (personal animal : Nat) : Nat := personal + animal

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 2 = ["ר'", "שמעון"]) else
  if p = «rabbi-akiva» then decide ((words.drop 18).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 7 = ["זה", "המעביר", "שבעה", "מיני", "זכור", "על", "העין"]) ∧
    (definitionBy «shimon-bar-yochai» = 1 ∧ definitionBy «rabbi-akiva» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 45).take 6 = ["פתו", "נפלה", "מפיו", "מקלו", "נפלה", "מידו"]) ∧
    (a = 3 → b = 4 → omens a b = 7) := by
  refine ⟨by decide, ?_⟩
  unfold omens
  omega

end Talmud.SoothsayerAndDiviner
