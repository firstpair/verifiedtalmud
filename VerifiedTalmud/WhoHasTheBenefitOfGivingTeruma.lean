import VerifiedTalmud.Catalog
/-! 36b:5–6. The case arises only where one separates from his own produce for another’s pile; then both have a claim to choose the priest. The flags mark separating from one’s own produce and for another’s pile. “All the produce of your seed … and you shall give”: the choice belongs to the owner of the pile. Codes: 1 the owner of the pile, 2 the one who separates. -/
namespace Talmud.WhoHasTheBenefitOfGivingTeruma
open Catalog

def paragraph5 : List String := ["בעא", "מיניה", "רבי", "ירמיה", "מרבי", "זירא", "התורם", "משלו", "על", "של", "חבירו", "טובת", "הנאה", "של", "מי", "מי", "אמרינן", "אי", "לאו", "פירי", "דהאיך", "מי", "מתקנא", "כריא", "דההוא", "או", "דלמא", "אי", "לאו", "כריא", "דההוא", "לא", "הויין", "פירי", "דהדין", "תרומה"]
def paragraph6 : List String := ["אמר", "ליה", "אמר", "קרא", "(דברים", "יד,", "כב)", "את", "כל", "תבואת", "זרעך", "ונתת"]

def words : List String := paragraph5 ++ paragraph6
abbrev producePasses (fromOwn forOther : Bool) := fromOwn && forOther
abbrev chooser (pileOwner separator : Nat) : Nat := pileOwner

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 4 = ["בעא", "מיניה", "רבי", "ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 4).take 2 = ["מרבי", "זירא"]) else
  false

theorem textualCase (o f : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 6).take 9 = ["התורם", "משלו", "על", "של", "חבירו", "טובת", "הנאה", "של", "מי"]) ∧
    (producePasses o f = true ↔ o = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases f <;> decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 43).take 5 = ["את", "כל", "תבואת", "זרעך", "ונתת"]) ∧
    (chooser 1 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoHasTheBenefitOfGivingTeruma
