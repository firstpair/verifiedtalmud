import VerifiedTalmud.Catalog
/-! 26b:2–3. The flags mark that the word “mitzvot” appears in each passage and that the verbal analogy is accepted. Abaye says the individual, the Nasi and the community are then learned from one another. Knowing is written three times, for the individual, the Nasi and the community; since they are learned from one another, one mention would suffice, leaving two to teach that one who learns of his sin after Yom Kippur still brings a sin offering. -/
namespace Talmud.ThreeMentionsOfKnowingAndYomKippur
open Catalog

def paragraph2 : List String := ["אלא", "אמר", "אביי", "מהכא", "מכדי", "מצות", "מצות", "ילפי", "מהדדי"]
def paragraph3 : List String := ["כיון", "דילפי", "מהדדי", "למה", "לי", "דכתיב", "שלש", "ידיעות", "גבי", "יחיד", "וגבי", "נשיא", "וגבי", "צבור", "אם", "אינו", "ענין", "לגופיהן", "דהא", "גמרי", "להן", "מצות", "מצות", "תנהו", "ענין", "היכא", "דמתיידע", "ליה", "בתר", "יום", "הכיפורים", "הוא", "דמייתי", "חטאת"]

def words : List String := paragraph2 ++ paragraph3
abbrev learnedFromEachOther (sharedWord analogyAccepted : Bool) : Bool := sharedWord && analogyAccepted
abbrev spareMentions (written needed : Nat) : Nat := written - needed

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (w a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 5 = ["מכדי", "מצות", "מצות", "ילפי", "מהדדי"]) ∧
    (learnedFromEachOther w a = true ↔ w = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> decide

theorem consequence (w n : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 15).take 8 = ["שלש", "ידיעות", "גבי", "יחיד", "וגבי", "נשיא", "וגבי", "צבור"]) ∧
    (w = 3 → n = 1 → spareMentions w n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold spareMentions
  omega

end Talmud.ThreeMentionsOfKnowingAndYomKippur
