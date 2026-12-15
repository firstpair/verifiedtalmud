import VerifiedTalmud.Catalog
/-! 16a:1–3. The mishna lists Passover for grain, Shavuot for fruit of the tree, Rosh HaShana for all people and Sukkot for water: four times. The first flag marks a mishap before Passover, the second that it befell grain. Then the grain was judged at the previous Passover; after Passover it was judged at this one for the future, so the flag decides between past and future. -/
namespace Talmud.FourTimesTheWorldIsJudged
open Catalog

def paragraph1 : List String := ["מתני׳", "בארבעה", "פרקים", "העולם", "נידון", "בפסח", "על", "התבואה", "בעצרת", "על", "פירות", "האילן", "בר\"ה", "כל", "באי", "עולם", "עוברין", "לפניו", "כבני", "מרון", "שנאמר", "(תהלים", "לג,", "טו)", "היוצר", "יחד", "לבם", "המבין", "אל", "כל", "מעשיהם", "ובחג", "נידונין", "על", "המים:"]
def paragraph2 : List String := ["גמ׳", "הי", "תבואה", "אילימא", "הא", "תבואה", "דקיימא", "כל", "הני", "הרפתקי", "דעדו", "עלה", "אימת", "איתדון", "אלא", "תבואה", "דמזדרעא"]
def paragraph3 : List String := ["למימרא", "דחד", "דינא", "מתדנא", "והתניא", "תבואה", "שאירע", "בה", "קרי", "או", "אונס", "קודם", "הפסח", "נידונית", "לשעבר", "לאחר", "הפסח", "נידונית", "להבא", "אדם", "שאירע", "בו", "קרי", "או", "אונס", "קודם", "יוה\"כ", "נידון", "לשעבר", "לאחר", "יוה\"כ", "נידון", "להבא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev judgmentTimes : Nat := 4
abbrev judgedForPast (beforeFestival grain : Bool) : Bool := beforeFestival && grain

theorem textualCase (n : Nat) :
    ((words.drop 1).take 4 = ["בארבעה", "פרקים", "העולם", "נידון"]) ∧
    (n = judgmentTimes → n = 4) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

theorem consequence (b g : Bool) :
    ((words.drop 63).take 4 = ["קודם", "הפסח", "נידונית", "לשעבר"]) ∧
    (judgedForPast b true = b ∧ judgedForPast false g = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases g <;> decide

end Talmud.FourTimesTheWorldIsJudged
