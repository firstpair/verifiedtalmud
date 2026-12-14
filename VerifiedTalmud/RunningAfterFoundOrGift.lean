import VerifiedTalmud.Catalog
/-! 12a:2. The first flag marks that the owner runs after it, the second that he could reach it. A gift is acquired by his field even if he runs and cannot reach it. Rabbi Abba bar Kahana is the catalog’s Rebbi Abba bar Kahana. -/
namespace Talmud.RunningAfterFoundOrGift
open Catalog

def words : List String := ["גופא", "ראה", "אותן", "רצין", "אחר", "המציאה", "וכו'", "אמר", "רבי", "ירמיה", "אמר", "רבי", "יוחנן", "והוא", "שרץ", "אחריהן", "ומגיען", "בעי", "רבי", "ירמיה", "במתנה", "היאך", "קבלה", "מיניה", "ר'", "אבא", "בר", "כהנא", "אע\"פ", "שרץ", "אחריהן", "ואין", "מגיען"]

abbrev acquiresFound (ran reaches : Bool) : Bool := ran && reaches
abbrev acquiresGift (ran reaches : Bool) : Bool := ran

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 9).take 1 = ["ירמיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 1 = ["יוחנן"]) else
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 25).take 3 = ["אבא", "בר", "כהנא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-abba-b-kahana» = true ∧
     (words.drop 13).take 4 = ["והוא", "שרץ", "אחריהן", "ומגיען"]) ∧
    (acquiresFound true true = true ∧ acquiresFound true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-abba-b-kahana» = true ∧
     (words.drop 29).take 4 = ["שרץ", "אחריהן", "ואין", "מגיען"]) ∧
    (acquiresGift true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RunningAfterFoundOrGift
