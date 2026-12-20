import VerifiedTalmud.Catalog
/-! 82a:13–14. Index a single line of descent by consecutive generations. Interpreting the verse in both directions counts adjacent generations exactly once in either order. Equal and nonconsecutive generations are excluded in this single-line model. Put the middle generation first, followed by its parent and child. Each later act is independently counted. With the middle last there is only one completing act but two pairs, the case that Sumakhos reports from Rabbi Meir. This counts acts separately from the disputed liabilities. -/
namespace Talmud.AParentOnEitherSide
open Catalog

def paragraph13 : List String := ["גמ׳", "אמאי", "(ויקרא", "כב,", "כח)", "אותו", "ואת", "בנו", "אמר", "רחמנא", "ולא", "בנו", "ואותו", "לא", "ס\"ד", "דתניא", "אותו", "ואת", "בנו", "אין", "לי", "אלא", "אותו", "ואת", "בנו", "אותו", "ואת", "אמו", "מנין"]
def paragraph14 : List String := ["כשהוא", "אומר", "לא", "תשחטו", "הרי", "כאן", "שנים", "הא", "כיצד", "אחד", "השוחט", "את", "הפרה", "ואחד", "השוחט", "את", "אמה", "ואחד", "השוחט", "את", "בנה", "שנים", "האחרונים", "חייבין"]
def context82ap12 : List String := ["שחטה", "ואת", "בת", "בתה", "ואחר", "כך", "שחט", "בתה", "סופג", "את", "הארבעים", "סומכוס", "אומר", "משום", "רבי", "מאיר", "סופג", "שמונים:"]
def context82ap11 : List String := ["מתני׳", "שחט", "פרה", "ואח\"כ", "שני", "בניה", "סופג", "שמונים", "שחט", "שני", "בניה", "ואחר", "כך", "שחטה", "סופג", "את", "הארבעים", "שחטה", "ואת", "בתה", "ואת", "בת", "בתה", "סופג", "שמונים"]
def context82bp1 : List String := ["האי", "מיבעי", "ליה", "לגופיה", "א\"כ", "ליכתוב", "לא", "תשחוט", "מאי", "לא", "תשחטו"]
def context82bp4 : List String := ["מאי", "לא", "תשחטו", "שמע", "מינה", "תרתי:"]
def words : List String := paragraph13 ++ paragraph14

abbrev adjacent (a b : Nat) := a + 1 = b ∨ b + 1 = a
def laterCount (a b c : Nat) :=
  (if decide (adjacent a b) then 1 else 0) + (if decide (adjacent a c ∨ adjacent b c) then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((context82ap12.drop 11).take 1 = ["סומכוס"]) else
  if p = «rabbi-meir» then decide ((context82ap12.drop 14).take 2 = ["רבי", "מאיר"]) else
  false

theorem bothOrders (a b : Nat) :
    ((context82ap11.drop 8).take 9 = ["שחט", "שני", "בניה", "ואחר", "כך", "שחטה", "סופג", "את", "הארבעים"] ∧
     (words.drop 5).take 8 = ["אותו", "ואת", "בנו", "אמר", "רחמנא", "ולא", "בנו", "ואותו"] ∧
     (words.drop 25).take 4 = ["אותו", "ואת", "אמו", "מנין"] ∧
     (words.drop 42).take 4 = ["ואחד", "השוחט", "את", "אמה"]) ∧
    ((adjacent a b ↔ adjacent b a) ∧ (adjacent a b ↔ max a b = min a b + 1)) := by
  refine ⟨by decide, ?_⟩
  unfold adjacent
  omega

theorem laterActors :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbi-meir» = true ∧
     (context82bp1.drop 8).take 3 = ["מאי", "לא", "תשחטו"] ∧
     (context82bp4.drop 3).take 3 = ["שמע", "מינה", "תרתי:"] ∧
     (words.drop 50).take 3 = ["שנים", "האחרונים", "חייבין"]) ∧
    (laterCount 1 0 2 = 2 ∧ laterCount 0 2 1 = 1 ∧ adjacent 0 1 ∧ adjacent 2 1) := by
  refine ⟨by decide, ?_⟩
  unfold laterCount adjacent <;> decide

end Talmud.AParentOnEitherSide
