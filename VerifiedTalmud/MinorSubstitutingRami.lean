import VerifiedTalmud.Catalog
/-! 2b:5–6. Lashes too. Minor of vow age. -/
namespace Talmud.MinorSubstitutingRami
open Catalog

def paragraph5 : List String := ["איצטריך", "מהו", "דתימא", "ה\"מ", "עונש", "דשוה", "בין", "ביחיד", "בין", "בצבור", "אבל", "הכא", "כיון", "דעונש", "שאינה", "שוה", "בכל", "הוא", "דתנן", "אין", "הצבור", "והשותפין", "עושין", "תמורה", "אשה", "נמי", "כי", "עבדא", "לא", "לקיא", "קמ\"ל"]
def paragraph6 : List String := ["בעי", "רמי", "בר", "חמא", "קטן", "מהו", "שימיר", "היכי", "דמי", "אילימא", "בקטן", "שלא", "הגיע", "לעונת", "נדרים", "לא", "תיבעי", "לך", "דכיון", "אקדושי", "לא", "אקדיש", "אמורי", "ממיר", "אלא", "כי", "קמבעיא", "ליה", "בקטן", "שהגיע", "לעונת", "נדרים"]

def words : List String := paragraph5 ++ paragraph6
abbrev vowAge4911 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 32).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 24).take 7 = ["אשה", "נמי", "כי", "עבדא", "לא", "לקיא", "קמ\"ל"]) ∧
    (vowAge4911 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 59).take 4 = ["בקטן", "שהגיע", "לעונת", "נדרים"]) ∧
    (vowAge4911 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorSubstitutingRami
