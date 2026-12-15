import VerifiedTalmud.Catalog
/-! 29a:1–3. A maneh is a hundred dinars. He pays the higher value, two hundred, since “he shall give the money and it shall be his”. What he redeemed is redeemed, and he gives only a maneh, a hundred dinars. -/
namespace Talmud.PulledAtAHundredRedeemedAtTwo
open Catalog

def paragraph1 : List String := ["עד", "שימשוך", "ויחזיק", "משכו", "במנה", "ולא", "הספיק", "לפדותו", "עד", "שעמד", "במאתים", "נותן", "מאתים", "מאי", "טעמא", "(ויקרא", "כז,", "יט)", "ונתן", "הכסף", "וקם", "לו"]
def paragraph2 : List String := ["משכו", "במאתים", "ולא", "הספיק", "לפדותו", "עד", "שעמד", "במנה", "נותן", "מאתים", "מאי", "טעמא", "לא", "יהא", "כח", "הדיוט", "חמור", "מהקדש"]
def paragraph3 : List String := ["פדאו", "במאתים", "ולא", "הספיק", "למושכו", "עד", "שעמד", "במנה", "נותן", "מאתים", "מאי", "טעמא", "(ויקרא", "כז,", "יט)", "ונתן", "הכסף", "וקם", "לו", "פדאו", "במנה", "ולא", "הספיק", "למושכו", "עד", "שעמד", "במאתים", "מה", "שפדה", "פדוי", "ואין", "נותן", "אלא", "מנה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev treasuryPrice (atPull atNow : Nat) : Nat := max atPull atNow
abbrev redeemedPays (atRedeem atNow : Nat) : Nat := atRedeem

theorem textualCase (n : Nat) :
    ((words.drop 3).take 10 = ["משכו", "במנה", "ולא", "הספיק", "לפדותו", "עד", "שעמד", "במאתים", "נותן", "מאתים"]) ∧
    (treasuryPrice 100 200 = n → n = 200) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [treasuryPrice] at h
  omega

theorem consequence (n : Nat) :
    ((words.drop 59).take 15 = ["פדאו", "במנה", "ולא", "הספיק", "למושכו", "עד", "שעמד", "במאתים", "מה", "שפדה", "פדוי", "ואין", "נותן", "אלא", "מנה"]) ∧
    (redeemedPays 100 200 = n → n = 100) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [redeemedPays] at h
  omega

end Talmud.PulledAtAHundredRedeemedAtTwo
