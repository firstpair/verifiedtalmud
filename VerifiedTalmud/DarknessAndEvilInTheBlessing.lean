import VerifiedTalmud.Catalog
/-! 11b:2–4. The definition maps a word of Isaiah 45:7 to the word said in the blessing. The answer is that the blessing follows the verse as written. There the blessing says “creates all” as a euphemism; so the Gemara asks why not a euphemism for darkness too. -/
namespace Talmud.DarknessAndEvilInTheBlessing
open Catalog

def paragraph2 : List String := ["לימא", "יוצר", "אור", "ובורא", "נוגה"]
def paragraph3 : List String := ["כדכתיב", "קאמרינן"]
def paragraph4 : List String := ["אלא", "מעתה", "(ישעיהו", "מה,", "ז)", "עושה", "שלום", "ובורא", "רע", "מי", "קא", "אמרינן", "כדכתיב", "אלא", "כתיב", "רע", "וקרינן", "הכל", "לישנא", "מעליא", "הכא", "נמי", "לימא", "נוגה", "לישנא", "מעליא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev formulaWord (verseWord : String) : String := if verseWord = "רע" then "הכל" else verseWord

theorem textualCase  :
    ((words.drop 5).take 2 = ["כדכתיב", "קאמרינן"]) ∧
    (formulaWord "חשך" = "חשך") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 7 = ["אלא", "כתיב", "רע", "וקרינן", "הכל", "לישנא", "מעליא"]) ∧
    (formulaWord "רע" = "הכל" ∧ formulaWord "חשך" ≠ "הכל") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DarknessAndEvilInTheBlessing
