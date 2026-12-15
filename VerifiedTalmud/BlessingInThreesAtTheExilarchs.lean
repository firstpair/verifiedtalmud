import VerifiedTalmud.Catalog
/-! 50a:14. Rava says at the Exilarch’s they bless in groups of three; a table of thirty (a number assumed for illustration) makes ten groups. The flags mark that the Exilarch blesses and that his blessing is audible. Because of the noise nobody hears it, so it does not exempt them. -/
namespace Talmud.BlessingInThreesAtTheExilarchs
open Catalog

def words : List String := ["אמר", "רבא", "כי", "אכלינן", "רפתא", "בי", "ריש", "גלותא", "מברכינן", "ג'", "ג'", "וליברכו", "י'", "י'", "שמע", "ריש", "גלותא", "ואיקפד", "וניפקו", "בברכתא", "דריש", "גלותא", "איידי", "דאוושו", "כ\"ע", "לא", "שמעי"]

abbrev groups (diners per : Nat) : Nat := diners / per
abbrev fulfilledByExilarch (exilarchBlesses audible : Bool) : Bool := exilarchBlesses && audible

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 3 = ["מברכינן", "ג'", "ג'"]) ∧
    (d = 30 → groups d 3 = 10) := by
  refine ⟨by decide, ?_⟩
  unfold groups
  omega

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 5 = ["איידי", "דאוושו", "כ\"ע", "לא", "שמעי"]) ∧
    (fulfilledByExilarch e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BlessingInThreesAtTheExilarchs
