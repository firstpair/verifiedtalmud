import VerifiedTalmud.Catalog
/-! 2b:5–6. One account says he had it as a tradition, the other that he had heard a baraita. Days of the festival are numbered, with the lulav taken up on the first and set down on the seventh. -/
namespace Talmud.RainMentionFromLulav
open Catalog

def paragraph5 : List String := ["תא", "שמע", "דאמר", "רבי", "אבהו", "לא", "למדה", "ר'", "אליעזר", "אלא", "מלולב", "איכא", "דאמרי", "ר'", "אבהו", "גמרא", "גמיר", "לה", "ואיכא", "דאמרי", "מתניתא", "שמיע", "ליה"]
def paragraph6 : List String := ["מאי", "היא", "דתניא", "מאימתי", "מזכירין", "על", "הגשמים", "רבי", "אליעזר", "אומר", "משעת", "נטילת", "לולב", "ר'", "יהושע", "אומר", "משעת", "הנחתו"]

def words : List String := paragraph5 ++ paragraph6
abbrev mentionFrom (p : Person) : Nat := if p = «rabbi-eliezer-b-hyrcanus» then 1 else if p = «rabbi-yehoshua-b-hananyah» then 7 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 3).take 2 = ["רבי", "אבהו"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 30).take 3 = ["רבי", "אליעזר", "אומר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 37).take 2 = ["יהושע", "אומר"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 11).take 2 = ["איכא", "דאמרי"] ∧
     (words.drop 18).take 5 = ["ואיכא", "דאמרי", "מתניתא", "שמיע", "ליה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 33).take 3 = ["משעת", "נטילת", "לולב"] ∧
     (words.drop 39).take 2 = ["משעת", "הנחתו"]) ∧
    (mentionFrom «rabbi-eliezer-b-hyrcanus» < mentionFrom «rabbi-yehoshua-b-hananyah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RainMentionFromLulav
