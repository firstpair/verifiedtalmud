import VerifiedTalmud.Catalog
/-! 130a:6–8. The number counts the others who accompany the man carrying the scalpel. The dilemma is whether “witnesses” means he and one more or he and two more. If the bearer is accompanied by two others, the plural “witnesses” refers to two people besides him, and three are present. The Gemara answers that one other also fits, since both are fit to testify elsewhere. -/
namespace Talmud.WitnessesForTheCoveredScalpel
open Catalog

def paragraph6 : List String := ["תניא", "אידך", "מביאו", "מגולה", "ואין", "מביאו", "מכוסה", "דברי", "ר\"א", "ר'", "יהודה", "אומר", "משום", "ר\"א", "נוהגין", "היו", "בשעת", "הסכנה", "שהיו", "מביאין", "מכוסה", "ע\"פ", "עדים"]
def paragraph7 : List String := ["איבעיא", "להו", "עדים", "דקאמר", "איהו", "וחד", "או", "דילמא", "הוא", "ותרי"]
def paragraph8 : List String := ["ת\"ש", "ובסכנה", "מכסהו", "ע\"פ", "עדים", "אי", "אמרת", "בשלמא", "הוא", "ותרי", "שפיר", "אלא", "אי", "אמרת", "הוא", "וחד", "מאי", "עדים", "שראוים", "להעיד", "במקום", "אחר:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev present (others : Nat) : Nat := 1 + others

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 4 = ["ר'", "יהודה", "אומר", "משום"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 6 = ["איהו", "וחד", "או", "דילמא", "הוא", "ותרי"]) ∧
    (present k = 2 ∨ present k = 3 ↔ k = 1 ∨ k = 2) := by
  refine ⟨by decide, ?_⟩
  unfold present
  omega

theorem consequence (k : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 38).take 6 = ["אי", "אמרת", "בשלמא", "הוא", "ותרי", "שפיר"]) ∧
    (present k = 3 → k ≥ 2) := by
  refine ⟨by decide, ?_⟩
  unfold present
  omega

end Talmud.WitnessesForTheCoveredScalpel
