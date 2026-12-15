import VerifiedTalmud.Catalog
/-! 133b:6–7. His son did not behave properly, so he consecrated his wealth rather than leave it to him; the flags mark the son’s conduct and the father’s wealth. The son married the daughter of King Yannai’s crown-maker. The father, יוסף בן יועזר, is left unnamed: the catalog has Yose ben Yoezer (יוסי) and the identification is not settled. A statement to the Most High is like delivery to a commoner, so a price he names binds him; let them appraise it. The flags mark a statement to the Temple and that it was spoken. -/
namespace Talmud.PearlInTheFishAndTheTreasurers
open Catalog

def paragraph6 : List String := ["ת\"ש", "דיוסף", "בן", "יועזר", "היה", "לו", "בן", "שלא", "היה", "נוהג", "כשורה", "הוה", "ליה", "עיליתא", "דדינרי", "קם", "אקדשה", "אזיל", "נסיב", "בת", "גאדיל", "כלילי", "דינאי", "מלכא", "אולידה", "דביתהו", "זבין", "לה", "ביניתא", "קרעה", "אשכח", "בה", "מרגליתא"]
def paragraph7 : List String := ["אמרה", "ליה", "לא", "תמטייה", "למלכא", "דשקלי", "לה", "מינך", "בדמי", "קלילי", "זיל", "אמטייה", "לגבי", "גזברי", "ולא", "תשיימה", "את", "דאמירתו", "לגבוה", "כמסירתו", "להדיוט", "אלא", "לשיימוה", "אינהו"]

def words : List String := paragraph6 ++ paragraph7
abbrev consecrates (sonImproper ownsWealth : Bool) : Bool := sonImproper && ownsWealth
abbrev bindingWord (toTemple spoken : Bool) : Bool := toTemple && spoken

def inPassage (p : Person) : Bool :=
  if p = «yannai» then decide ((words.drop 22).take 2 = ["דינאי", "מלכא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «yannai» = true ∧
     (words.drop 4).take 7 = ["היה", "לו", "בן", "שלא", "היה", "נוהג", "כשורה"]) ∧
    (consecrates true w = w ∧ consecrates false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «yannai» = true ∧
     (words.drop 50).take 4 = ["דאמירתו", "לגבוה", "כמסירתו", "להדיוט"]) ∧
    (bindingWord true true = true ∧ bindingWord false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PearlInTheFishAndTheTreasurers
