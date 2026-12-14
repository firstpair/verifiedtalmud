import VerifiedTalmud.Catalog
/-! 36b:9–10. A true flag marks the first clause. Shmuel tells Rav Yehuda to follow this division. The parallel statement in Rabbi Yoḥanan’s name gives a practical difference between the two views. -/
namespace Talmud.MishnahSplitAuthors
open Catalog

def paragraph9 : List String := ["אמרי", "אין", "דהא", "אמר", "ליה", "שמואל", "לרב", "יהודה", "שיננא", "שבוק", "מתניתין", "ותא", "בתראי", "רישא", "ר'", "ישמעאל", "וסיפא", "ר'", "עקיבא"]
def paragraph10 : List String := ["(אתמר", "נמי", "אמר", "ר'", "יוחנן", "הקדישו", "ניזק", "איכא", "בינייהו)"]

def words : List String := paragraph9 ++ paragraph10
abbrev author (first : Bool) : Person := if first then «rabbi-yishmael-b-elisha» else «rabbi-akiva»

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 2 = ["לרב", "יהודה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 15).take 1 = ["ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 18).take 1 = ["עקיבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 6 = ["רישא", "ר'", "ישמעאל", "וסיפא", "ר'", "עקיבא"]) ∧
    (author true = «rabbi-yishmael-b-elisha» ∧ author false = «rabbi-akiva») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 3 = ["הקדישו", "ניזק", "איכא"]) ∧
    (author true ≠ author false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MishnahSplitAuthors
