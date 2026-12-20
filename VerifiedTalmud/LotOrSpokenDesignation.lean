import VerifiedTalmud.Catalog
/-! 40b:10, 40b:11–12. Represent only designation as the sin offering. A successful draw for this purpose suffices even if nothing is pronounced. Speech by itself is excluded. For the anonymous Sifra attributed here to Rabbi Yehuda, compare extending the efficacy of speech with the restrictive verse. The one separating case shows why the lot remains indispensable. -/
namespace Talmud.LotOrSpokenDesignation
open Catalog

def paragraph10 : List String := ["ת\"ש", "(ויקרא", "טז,", "ט)", "ועשהו", "חטאת", "הגורל", "עושהו", "חטאת", "ואין", "השם", "עושהו", "חטא'"]
def paragraph11 : List String := ["שיכול", "והלא", "דין", "הוא", "ומה", "במקום", "שלא", "קידש", "הגורל", "קידש", "השם", "מקום", "שקידש", "הגורל", "אינו", "דין", "שיקדש", "השם"]
def paragraph12 : List String := ["ת\"ל", "ועשהו", "חטאת", "הגורל", "עושה", "חטאת", "ואין", "השם", "עושה", "חטאת"]
def context41ap1 : List String := ["סתם", "סיפרא", "מני", "רבי", "יהודה", "וקא", "תני", "הגורל", "עושה", "חטאת", "ואין", "השם", "עושה", "חטאת", "אלמא", "הגרלה", "מעכבא", "תיובתא", "דמאן", "דאמר", "הגרלה", "לא", "מעכבא", "תיובתא"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph12

def goat (lot name : Bool) := if lot then true else name && false
def inferred (lot name : Bool) := lot || name

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context41ap1.drop 3).take 2 = ["רבי", "יהודה"]) else
  false

theorem twoMethods (l s : Bool) :
    ((words.drop 6).take 6 = ["הגורל", "עושהו", "חטאת", "ואין", "השם", "עושהו"]) ∧
    (goat l s = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem failedInference (l s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context41ap1.drop 14).take 3 = ["אלמא", "הגרלה", "מעכבא"] ∧
     (words.drop 18).take 6 = ["במקום", "שלא", "קידש", "הגורל", "קידש", "השם"] ∧
     (words.drop 34).take 7 = ["הגורל", "עושה", "חטאת", "ואין", "השם", "עושה", "חטאת"]) ∧
    (inferred l s ≠ goat l s ↔ l = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

end Talmud.LotOrSpokenDesignation
