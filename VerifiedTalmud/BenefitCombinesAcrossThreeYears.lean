import VerifiedTalmud.Catalog
/-! 18b:16–18. Amounts are in half-perutot. Rava cites the baraita: benefit today and benefit tomorrow, even three years apart, combine to the peruta, “tim’ol ma’al”. The first flag says the sin is a ritual prohibition, the second that it involves money. Yom Kippur atones for prohibitions, not for monetary obligations such as misuse of consecrated property. -/
namespace Talmud.BenefitCombinesAcrossThreeYears
open Catalog

def paragraph16 : List String := ["איתיביה", "רבא", "אכל", "היום", "אכל", "למחר", "נהנה", "היום", "נהנה", "למחר", "אכל", "היום", "נהנה", "למחר", "נהנה", "היום", "אכל", "למחר", "ואפילו", "מכאן", "ועד", "שלש", "שנים", "מנין", "שהן", "מצטרפין", "זה", "עם", "זה"]
def paragraph17 : List String := ["ת\"ל", "(ויקרא", "ה,", "טו)", "תמעול", "מעל", "ריבה", "ואמאי", "הא", "כיפר", "עליה", "יום", "הכפורים"]
def paragraph18 : List String := ["אמרי", "כי", "מכפר", "יוה\"כ", "על", "איסורא", "על", "ממונא", "לא", "מכפר"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev misuseLiable (halfToday halfLater : Nat) : Bool := halfToday + halfLater ≥ 2
abbrev yomKippurAtones (ritualSin monetarySin : Bool) : Bool := ritualSin && !monetarySin

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 11 = ["ואפילו", "מכאן", "ועד", "שלש", "שנים", "מנין", "שהן", "מצטרפין", "זה", "עם", "זה"]) ∧
    (misuseLiable a b = true ↔ a + b ≥ 2) := by
  refine ⟨by decide, ?_⟩
  simp [misuseLiable]

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 43).take 9 = ["כי", "מכפר", "יוה\"כ", "על", "איסורא", "על", "ממונא", "לא", "מכפר"]) ∧
    (yomKippurAtones a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BenefitCombinesAcrossThreeYears
