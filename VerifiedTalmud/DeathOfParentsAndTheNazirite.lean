import VerifiedTalmud.Catalog
/-! 43a:7–8. The first flag says the impurity comes from a death, the second that it is a parent’s. Rabbi (Yehuda HaNasi) reads the verse: the nazirite may not become impure through his parents’ death, but he may through their leprosy or flux. Death bars him even for a parent; other impurity of the parent does not. The verse could have said “when he dies”; the extra form במותם yields a second teaching. The number counts the extra forms, and one extra form gives two lessons. -/
namespace Talmud.DeathOfParentsAndTheNazirite
open Catalog

def paragraph7 : List String := ["ולמ\"ד", "מלהחלו", "הכתיב", "במותם", "מיבעי", "ליה", "לכדרבי", "דתניא", "רבי", "אומר", "במותם", "אינו", "מטמא", "אבל", "מטמא", "בנגעתם", "ובזיבתם"]
def paragraph8 : List String := ["ולמאן", "דאמר", "במותם", "הא", "מיבעי", "ליה", "להאי", "סברא", "א\"כ", "לימא", "קרא", "במות", "מאי", "במותם", "שמעת", "מינה", "תרתי"]

def words : List String := paragraph7 ++ paragraph8
abbrev barred (byDeath ofParent : Bool) : Bool := byDeath
abbrev lessons (extraLetters : Nat) : Nat := 1 + extraLetters

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 8).take 3 = ["רבי", "אומר", "במותם"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 10).take 7 = ["במותם", "אינו", "מטמא", "אבל", "מטמא", "בנגעתם", "ובזיבתם"]) ∧
    (barred true p = true ∧ barred false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 29).take 5 = ["מאי", "במותם", "שמעת", "מינה", "תרתי"]) ∧
    (lessons 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeathOfParentsAndTheNazirite
