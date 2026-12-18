import VerifiedTalmud.Catalog
/-! 45b:5–6. Read Rabban Shimon ben Gamliel’s reservation as a preference within the valid category. Rabbi Elazar adds another condition to the distinction between priest and animal. Represent the three color glosses by distinct codes, with red one and white two. The correction exchanges the last two while preserving the first. -/
namespace Talmud.ValidityAndPreferenceInBekhorot
open Catalog

def paragraph5 : List String := ["מתני׳", "הכושי", "הגיחור", "והלבקן", "והקפח", "והננס", "והחרש", "והשוטה", "והשיכור", "ובעלי", "נגעים", "טהורים", "פסולין", "באדם", "וכשרים", "בבהמה", "רשב\"ג", "אומר", "שוטה", "מן", "הבהמה", "אינה", "מן", "המובחר", "רבי", "אלעזר", "אומר", "אף", "בעלי", "הדלדולין", "פסולין", "באדם", "וכשרין", "בבהמה:"]
def paragraph6 : List String := ["גמ׳", "כושי", "אוכמא", "גיחור", "חיוורא", "לבקן", "סומקא", "איני", "והא", "ההוא", "דאמר", "להו", "מאן", "בעי", "לוקיאני", "ואישתכח", "חיוורא", "אלא", "כושי", "אוכמא", "גיחור", "סומקא", "כדאמרי", "אינשי", "סומקא", "גיחיא", "לבקן", "חיוורא", "כההוא", "דאמר", "להו", "מאן", "בעי", "לוקיאני", "ואישתכח", "חיוורי:"]

def words : List String := paragraph5 ++ paragraph6
inductive Gloss1315 where
  | kushi | gihor | lavkan
  deriving DecidableEq
open Gloss1315
abbrev gloss1315 (revised : Bool) (g : Gloss1315) := match g with
  | kushi => 0
  | gihor => if revised then 1 else 2
  | lavkan => if revised then 2 else 1
abbrev preferred1315 (valid concern : Bool) := valid && !concern

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 16).take 1 = ["רשב\"ג"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 24).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 12).take 4 = ["פסולין", "באדם", "וכשרים", "בבהמה"] ∧
     (words.drop 21).take 3 = ["אינה", "מן", "המובחר"] ∧
     (words.drop 27).take 7 = ["אף", "בעלי", "הדלדולין", "פסולין", "באדם", "וכשרין", "בבהמה:"]) ∧
    (preferred1315 true true = false ∧ preferred1315 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Gloss1315) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 37).take 4 = ["גיחור", "חיוורא", "לבקן", "סומקא"] ∧
     (words.drop 54).take 2 = ["גיחור", "סומקא"] ∧
     (words.drop 60).take 2 = ["לבקן", "חיוורא"]) ∧
    (gloss1315 true g = gloss1315 false g ↔ g = kushi) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ValidityAndPreferenceInBekhorot
