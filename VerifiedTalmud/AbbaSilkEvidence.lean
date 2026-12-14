import VerifiedTalmud.Catalog
/-! 85b:5. Model the combination in Rabbi Abba’s decision, without asserting that it is the only possible proof of ownership. Means represents wealth consistent with ownership. Keep wealth and access fixed. Regular access supplies an alternative explanation for knowing the identifying mark. -/
namespace Talmud.AbbaSilkEvidence
open Catalog

def words : List String := ["ההוא", "דאפקיד", "מטכסא", "בי", "רב", "דימי", "אחוה", "דרב", "ספרא", "שכיב", "רב", "דימי", "ולא", "פקיד", "אתא", "לקמיה", "דרבי", "אבא", "אמר", "להו", "חדא", "דידענא", "ביה", "ברב", "דימי", "דלא", "אמיד", "ועוד", "הא", "קא", "יהיב", "סימנא", "ולא", "אמרן", "אלא", "דלא", "רגיל", "דעייל", "ונפיק", "להתם", "אבל", "רגיל", "דעייל", "ונפיק", "להתם", "אימא", "איניש", "אחרינא", "אפקיד", "ואיהו", "מיחזא", "חזא"]

abbrev evidence (means mark access : Bool) := !means && mark && !access

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi-brother-of-rav-safra» then decide ((words.drop 5).take 1 = ["דימי"]) else
  if p = «rav-safra» then decide ((words.drop 8).take 1 = ["ספרא"]) else
  if p = «rabbi-abba» then decide ((words.drop 17).take 1 = ["אבא"]) else
  false

theorem textualCase (m s : Bool) :
    (inPassage «rav-dimi-brother-of-rav-safra» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 20).take 7 = ["חדא", "דידענא", "ביה", "ברב", "דימי", "דלא", "אמיד"] ∧
     (words.drop 27).take 5 = ["ועוד", "הא", "קא", "יהיב", "סימנא"]) ∧
    (evidence m s false ≠ evidence m s true ↔ m = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (m a : Bool) :
    (inPassage «rav-dimi-brother-of-rav-safra» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 40).take 5 = ["אבל", "רגיל", "דעייל", "ונפיק", "להתם"] ∧
     (words.drop 45).take 7 = ["אימא", "איניש", "אחרינא", "אפקיד", "ואיהו", "מיחזא", "חזא"]) ∧
    (evidence m true a ≠ evidence m false a ↔ m = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> decide

end Talmud.AbbaSilkEvidence
