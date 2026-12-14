import VerifiedTalmud.Catalog
/-! 44a:15–16. The flags mark Rabbi Yosei’s view and a child already born. A born son of a priest by a divorcée disqualifies his father’s slaves from teruma on every view. A fetus does not disqualify them, against Rabbi Yosei who says a fetus does too. -/
namespace Talmud.DayOldBoyAndHisFathersSlaves
open Catalog

def paragraph15 : List String := ["קראי", "אתרוץ", "אלא", "מתניתין", "מאי", "אריא", "בן", "יום", "אחד", "אפי'", "עובר", "נמי", "אמר", "רב", "ששת", "הב\"ע", "בכהן", "שיש", "לו", "שתי", "נשים", "אחת", "גרושה", "ואחת", "שאינה", "גרושה", "ויש", "לו", "בנים", "משאינה", "גרושה", "ויש", "לו", "בן", "יום", "אחד", "מן", "הגרושה"]
def paragraph16 : List String := ["דפוסל", "בעבדי", "אביו", "מלאכול", "בתרומה", "ולאפוקי", "מדר'", "יוסי", "דאמר", "עובר", "נמי", "פוסל", "קמ\"ל", "בן", "יום", "אחד", "אין", "עובר", "לא"]

def words : List String := paragraph15 ++ paragraph16
abbrev disqualifiesSlaves (yoseiView born : Bool) := born || yoseiView

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 13).take 2 = ["רב", "ששת"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 45).take 1 = ["יוסי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 12).take 3 = ["אמר", "רב", "ששת"]) ∧
    (disqualifiesSlaves y true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 51).take 6 = ["בן", "יום", "אחד", "אין", "עובר", "לא"]) ∧
    (disqualifiesSlaves false b = b ∧ disqualifiesSlaves true false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DayOldBoyAndHisFathersSlaves
