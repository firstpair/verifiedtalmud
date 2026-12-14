import VerifiedTalmud.Catalog
/-! 44b:5–6. The first flag marks people who knowingly serve as a partition, the second a repeated use of them. A partition of unaware people does not permit a knowing one. Rava’s attendants once brought the flasks in behind an unaware crowd; the next Shabbat he forbade it, since a repeated use counts as a knowing one. -/
namespace Talmud.KnowingHumanPartitions
open Catalog

def paragraph5 : List String := ["הנהו", "בני", "גננא", "דאעילו", "מיא", "במחיצה", "של", "בני", "אדם", "נגדינהו", "שמואל", "אמר", "אם", "אמרו", "שלא", "מדעת", "יאמרו", "לדעת"]
def paragraph6 : List String := ["הנהו", "זיקי", "דהוה", "שדיין", "בריסתקא", "דמחוזא", "בהדי", "דאתא", "רבא", "מפירקיה", "אעלינהו", "ניהליה", "לשבתא", "אחריתי", "בעי", "עיילינהו", "ואסר", "להו", "דהוה", "ליה", "כלדעת", "ואסור"]

def words : List String := paragraph5 ++ paragraph6
abbrev allowed (knowing repeated : Bool) := !knowing && !repeated

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 3 = ["נגדינהו", "שמואל", "אמר"]) else
  if p = «rava» then decide ((words.drop 25).take 3 = ["דאתא", "רבא", "מפירקיה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 6 = ["אם", "אמרו", "שלא", "מדעת", "יאמרו", "לדעת"]) ∧
    (allowed true r = false ∧ allowed false r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (k : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 36).take 4 = ["דהוה", "ליה", "כלדעת", "ואסור"]) ∧
    (allowed k true = false ∧ allowed false false = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.KnowingHumanPartitions
