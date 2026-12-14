import VerifiedTalmud.Catalog
/-! 81a:12–14. The first flag says the mother-in-law prohibition came first, the second that the later prohibition is an expanded one. Rabbi Yosei judges by the first prohibition that applied; Rav Adda bar Ahava, who raises the question to Rava, is left unnamed because the catalog has two entries for him. Rabbi Abbahu says Rabbi Yosei concedes that an expanded prohibition also takes effect, so once the later prohibition is expanded he is judged for it too, whichever came first. -/
namespace Talmud.MotherInLawWhoBecameMarried
open Catalog

def paragraph12 : List String := ["עבר", "עבירה:", "תניא", "כיצד", "אמר", "רבי", "יוסי", "נידון", "בזיקה", "ראשונה", "הבאה", "עליו", "חמותו", "ונעשית", "אשת", "איש", "נידון", "בחמותו", "אשת", "איש", "ונעשית", "חמותו", "נידון", "באשת", "איש"]
def paragraph13 : List String := ["אמר", "ליה", "רב", "אדא", "בר", "אהבה", "לרבא", "חמותו", "ונעשית", "אשת", "איש", "נידון", "בחמותו"]
def paragraph14 : List String := ["לידון", "נמי", "אאיסור", "אשת", "איש", "דהא", "אמר", "ר'", "אבהו", "מודה", "ר'", "יוסי", "באיסור", "מוסיף"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev alsoMarriedWoman (motherInLawFirst expanded : Bool) : Bool := !motherInLawFirst || expanded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 5).take 3 = ["רבי", "יוסי", "נידון"]) else
  if p = «rava» then decide ((words.drop 31).take 1 = ["לרבא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 45).take 2 = ["ר'", "אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 12).take 6 = ["חמותו", "ונעשית", "אשת", "איש", "נידון", "בחמותו"]) ∧
    (alsoMarriedWoman true false = false ∧ alsoMarriedWoman false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 47).take 5 = ["מודה", "ר'", "יוסי", "באיסור", "מוסיף"]) ∧
    (alsoMarriedWoman m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MotherInLawWhoBecameMarried
