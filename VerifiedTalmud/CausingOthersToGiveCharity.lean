import VerifiedTalmud.Catalog
/-! 9a:13–14. One who causes others to give is ranked above one who gives himself; the ranks 2 and 1 only order the two. The flags mark a standing Temple, giving the shekel and giving charity; Rava urges the people of Meḥoza to charity in the same paragraph. -/
namespace Talmud.CausingOthersToGiveCharity
open Catalog

def paragraph13 : List String := ["(סימן", "גדול", "מקדש", "משה)", "א\"ר", "אלעזר", "גדול", "המעשה", "יותר", "מן", "העושה", "שנאמר", "(ישעיהו", "לב,", "יז)", "והיה", "מעשה", "הצדקה", "שלום", "ועבודת", "הצדקה", "השקט", "ובטח", "עד", "עולם", "זכה", "הלא", "פרוש", "לרעב", "לחמך", "לא", "זכה", "ועניים", "מרודים", "תביא", "בית"]
def paragraph14 : List String := ["אמר", "להו", "רבא", "לבני", "מחוזא", "במטותא", "מנייכו", "עושו", "בהדי", "הדדי", "כי", "היכי", "דליהוי", "לכו", "שלמא", "במלכותא", "וא\"ר", "אלעזר", "בזמן", "שבהמ\"ק", "קיים", "אדם", "שוקל", "שקלו", "ומתכפר", "לו", "עכשיו", "שאין", "בהמ\"ק", "קיים", "אם", "עושין", "צדקה", "מוטב", "ואם", "לאו", "באין", "עובדי", "כוכבים", "ונוטלין", "בזרוע", "ואעפ\"כ", "נחשב", "להן", "לצדקה", "שנאמר", "(ישעיהו", "ס,", "יז)", "ונוגשיך", "צדקה"]

def words : List String := paragraph13 ++ paragraph14
def rewardRank (causedOthers gaveHimself : Bool) : Nat := (if causedOthers then 2 else 0) + (if gaveHimself then 1 else 0)
abbrev atoned (templeStanding shekel charity : Bool) := (templeStanding && shekel) || (!templeStanding && charity)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 5).take 2 = ["אלעזר", "גדול"]) else
  if p = «rava» then decide ((words.drop 37).take 2 = ["להו", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 5 = ["גדול", "המעשה", "יותר", "מן", "העושה"]) ∧
    (rewardRank false true < rewardRank true false ∧ rewardRank true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     (words.drop 54).take 8 = ["בזמן", "שבהמ\"ק", "קיים", "אדם", "שוקל", "שקלו", "ומתכפר", "לו"]) ∧
    (atoned true true c = true ∧ atoned false s true = true ∧ atoned false s false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.CausingOthersToGiveCharity
