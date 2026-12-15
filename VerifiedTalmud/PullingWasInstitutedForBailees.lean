import VerifiedTalmud.Catalog
/-! 79a:12–13. The flags mark that the thief lifted the animal or took it out and that it was stolen from a bailee. Theft from a bailee is no different from theft from the owner, so a separate clause would teach nothing. The flags mark a purchaser and a bailee. Rabbi Elazar (the Amora Rabbi Elazar ben Pedat, as the Amoraic context shows) says that just as the Sages instituted pulling for purchasers they instituted it for bailees. -/
namespace Talmud.PullingWasInstitutedForBailees
open Catalog

def paragraph12 : List String := ["אמר", "ליה", "רב", "אשי", "לא", "תדחייה", "מה", "לי", "גנב", "שגנב", "מבית", "שומר", "מה", "לי", "גנב", "שגנב", "מבית", "בעלים"]
def paragraph13 : List String := ["אלא", "לאו", "שומר", "וש\"מ", "תיקנו", "משיכה", "בשומרין", "ש\"מ", "איתמר", "נמי", "אמר", "ר'", "אלעזר", "כדרך", "שתיקנו", "משיכה", "בלקוחות", "כך", "תיקנו", "משיכה", "בשומרין"]

def words : List String := paragraph12 ++ paragraph13
abbrev thiefLiable (liftedOrRemoved fromBailee : Bool) : Bool := liftedOrRemoved
abbrev pullingRequired (purchaser bailee : Bool) : Bool := purchaser || bailee

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 4 = ["אמר", "ליה", "רב", "אשי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 28).take 3 = ["אמר", "ר'", "אלעזר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 6).take 12 = ["מה", "לי", "גנב", "שגנב", "מבית", "שומר", "מה", "לי", "גנב", "שגנב", "מבית", "בעלים"]) ∧
    (thiefLiable l true = thiefLiable l false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 31).take 8 = ["כדרך", "שתיקנו", "משיכה", "בלקוחות", "כך", "תיקנו", "משיכה", "בשומרין"]) ∧
    (pullingRequired false true = true ∧ pullingRequired true b = true ∧ pullingRequired false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PullingWasInstitutedForBailees
