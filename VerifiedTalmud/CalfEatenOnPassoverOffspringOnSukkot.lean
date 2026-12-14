import VerifiedTalmud.Catalog
/-! 6a:17–19. Number the festivals Passover 0, Shavuot 1, Sukkot 2. The mother was eaten on Passover and the offspring on Sukkot, so one festival, Shavuot, passed between. On Rava’s view one festival passing violates a positive commandment, so keeping the offspring past Shavuot would have violated it. Rav Zevid answers in Rava’s name; the answer continues on the next page and is not modeled. -/
namespace Talmud.CalfEatenOnPassoverOffspringOnSukkot
open Catalog

def paragraph17 : List String := ["מיתיבי", "העיד", "ר'", "יהושע", "ור'", "פפייס", "על", "ולד", "שלמים", "שיקרב", "שלמים", "אמר", "ר'", "פפייס", "אני", "מעיד", "שהיתה", "לנו", "פרה", "של", "זבחי", "שלמים", "ואכלנוה", "בפסח", "ואכלנו", "ולדה", "שלמים", "בחג"]
def paragraph18 : List String := ["בשלמא", "בפסח", "לא", "אקרבוה", "אימור", "דמחוסר", "זמן", "הוה", "אלא", "ולדה", "בעצרת", "היכי", "משהי", "לה", "ועברי", "עליה", "בעשה"]
def paragraph19 : List String := ["אמר", "רב", "זביד", "משמיה", "דרבא", "כגון"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev passedBetween (eatenAt offeredAt : Nat) : Nat := offeredAt - eatenAt - 1
abbrev violatesPositive (festivalsPassed : Nat) : Bool := decide (festivalsPassed ≥ 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 1).take 3 = ["העיד", "ר'", "יהושע"]) else
  if p = «rabbi-pappeyas» then decide ((words.drop 4).take 3 = ["ור'", "פפייס", "על"]) else
  if p = «rav-zevid» then decide ((words.drop 45).take 3 = ["אמר", "רב", "זביד"]) else
  if p = «rava» then decide ((words.drop 48).take 2 = ["משמיה", "דרבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-pappeyas» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 6 = ["ואכלנוה", "בפסח", "ואכלנו", "ולדה", "שלמים", "בחג"]) ∧
    (passedBetween 0 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-pappeyas» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 6 = ["היכי", "משהי", "לה", "ועברי", "עליה", "בעשה"]) ∧
    (violatesPositive (passedBetween 0 2) = true ∧ violatesPositive 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CalfEatenOnPassoverOffspringOnSukkot
