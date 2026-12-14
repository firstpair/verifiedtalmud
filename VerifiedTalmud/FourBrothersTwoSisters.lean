import VerifiedTalmud.Catalog
/-! 26a:15–16. Of four brothers, the two married to the sisters died, leaving two; the widows perform ḥalitza and are not taken in levirate marriage. He may take her sister. The first flag marks that one widow is forbidden to him, the second that the other is. -/
namespace Talmud.FourBrothersTwoSisters
open Catalog

def paragraph15 : List String := ["מתני׳", "ארבעה", "אחין", "שנים", "מהם", "נשואים", "שתי", "אחיות", "ומתו", "הנשואים", "את", "האחיות", "הרי", "אלו", "חולצות", "ולא", "מתייבמות", "ואם", "קדמו", "וכנסו", "יוציאו", "רבי", "אליעזר", "אומר", "ב\"ש", "אומרים", "יקיים", "וב\"ה", "אומרי'", "יוציאו"]
def paragraph16 : List String := ["היתה", "אחת", "מהן", "אסור'", "על", "האחד", "איסור", "ערוה", "אסור", "בה", "ומותר", "באחות'", "והשני", "אסור", "בשתיהן"]

def words : List String := paragraph15 ++ paragraph16
abbrev brothersLeft (brothers married : Nat) : Nat := brothers - married
abbrev mayTakeOther (firstIsErvaToHim otherIsErvaToHim : Bool) := firstIsErvaToHim && !otherIsErvaToHim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 21).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (b m : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 8 = ["ארבעה", "אחין", "שנים", "מהם", "נשואים", "שתי", "אחיות", "ומתו"]) ∧
    (b = 4 → m = 2 → brothersLeft b m = 2) := by
  refine ⟨by decide, ?_⟩
  unfold brothersLeft
  omega

theorem consequence (o : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 36).take 5 = ["איסור", "ערוה", "אסור", "בה", "ומותר"]) ∧
    (mayTakeOther true o = !o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.FourBrothersTwoSisters
