import VerifiedTalmud.Catalog
/-! 82b:3. Record the attribution in Rav Naḥman bar Yitzḥak’s question to Rava. The question asks whether a student departs from Shmuel. The model stores only the one ruling cited. -/
namespace Talmud.ShmuelFollowsAkivaSale
open Catalog

def words : List String := ["א\"ל", "רב", "נחמן", "בר", "יצחק", "לרבא", "לימא", "ר'", "אלעזר", "לית", "ליה", "דשמואל", "רביה", "דאמר", "שמואל", "הלכה", "כר'", "עקיבא", "דאמר", "מוכר", "בעין", "יפה", "מוכר"]

abbrev rulesLike (p : Person) : Option Person := if p = «shmuel-(amora)» then some «rabbi-akiva» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 2).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «rava» then decide ((words.drop 5).take 1 = ["לרבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 14).take 1 = ["שמואל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 17).take 1 = ["עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 10 = ["דאמר", "שמואל", "הלכה", "כר'", "עקיבא", "דאמר", "מוכר", "בעין", "יפה", "מוכר"]) ∧
    (rulesLike «shmuel-(amora)» = some «rabbi-akiva») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 4 = ["לית", "ליה", "דשמואל", "רביה"]) ∧
    (rulesLike «rabbi-akiva» = none ∧ rulesLike «shmuel-(amora)» ≠ rulesLike «rabbi-akiva») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelFollowsAkivaSale
