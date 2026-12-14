import VerifiedTalmud.Catalog
/-! 32b:2–4. The first flag marks a living animal, the second reading the verse as “not sold”. As it makes a substitute while alive, so it is not redeemed while alive; that would leave it redeemable after slaughter, which cannot be. The same flags. “It shall not be redeemed” means it shall not be sold, so the tithe is not redeemed after slaughter either. -/
namespace Talmud.NotRedeemedMeansNotSold
open Catalog

def paragraph2 : List String := ["רב", "אשי", "אמר", "לא", "יגאל", "דמעשר", "לא", "ימכר", "הוא", "אמר", "רב", "אשי", "מנא", "אמינא", "לה", "דכתיב", "(ויקרא", "כז,", "לג)", "והיה", "הוא", "ותמורתו", "יהיה", "קודש", "לא", "יגאל"]
def paragraph3 : List String := ["אימתי", "עושה", "תמורה", "מחיים", "אימתי", "אינו", "נגאל", "מחיים", "הא", "לאחר", "שחיטה", "נגאל", "הא", "בעי", "העמדה", "והערכה"]
def paragraph4 : List String := ["אלא", "שמע", "מינה", "לא", "יגאל", "לא", "ימכר", "הוא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev redeemable (alive meansNotSold : Bool) := !alive && !meansNotSold

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 19).take 7 = ["והיה", "הוא", "ותמורתו", "יהיה", "קודש", "לא", "יגאל"]) ∧
    (redeemable true m = false ∧ redeemable false false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 45).take 5 = ["לא", "יגאל", "לא", "ימכר", "הוא"]) ∧
    (redeemable false true = false ∧ redeemable a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.NotRedeemedMeansNotSold
