import VerifiedTalmud.Catalog
/-! 5b:1–3. Only because the colleagues voted again to permit it; without a vote it would stand, since anything enacted by a vote needs another vote to permit it. The flag marks the second vote. Rabban Yoḥanan ben Zakkai; anyone the model marks as that colleague is he. The rabbi addressed by his students is not named in these paragraphs. -/
namespace Talmud.VoteNeedsAnotherVoteToPermit
open Catalog

def paragraph1 : List String := ["ובקש", "להפקירו", "לעניים", "אמרו", "לו", "תלמידיו", "רבי", "כבר", "נמנו", "עליך", "חבריך", "והתירוהו", "מאן", "חבריך", "רבן", "יוחנן", "בן", "זכאי"]
def paragraph2 : List String := ["טעמא", "דנמנו", "הא", "לא", "נמנו", "לא"]
def paragraph3 : List String := ["מאי", "ואומר", "ה\"ק", "מכדי", "כתיב", "(שמות", "יט,", "טו)", "היו", "נכונים", "לשלשת", "ימים", "אל", "תגשו", "אל", "אשה", "(דברים", "ה,", "ל)", "לך", "אמור", "להם", "שובו", "לכם", "לאהליכם", "למה", "לי", "שמע", "מינה", "כל", "דבר", "שבמנין", "צריך", "מנין", "אחר", "להתירו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev permitted (voted : Bool) : Bool := voted
abbrev colleague (p : Person) : Bool := decide (p = «rabban-yochanan-b-zakkai»)

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 14).take 4 = ["רבן", "יוחנן", "בן", "זכאי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 18).take 6 = ["טעמא", "דנמנו", "הא", "לא", "נמנו", "לא"]) ∧
    (permitted true = true ∧ permitted false = false ∧ permitted v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 12).take 6 = ["מאן", "חבריך", "רבן", "יוחנן", "בן", "זכאי"]) ∧
    (∀ p : Person, colleague p = true → p = «rabban-yochanan-b-zakkai») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.VoteNeedsAnotherVoteToPermit
