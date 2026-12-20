import VerifiedTalmud.Catalog
/-! 31b:13, 31b:15. Take the class called the asheira of Moses to be subject to destruction. Model that status by loss of all usable measure. It matters precisely for an otherwise long enough branch with a positive minimum. Rav Pappa confines the conflicting baraita to a fork-like separation. Compare the test rejecting every split with rejection of that special form. Hold other defects absent. -/
namespace Talmud.LossOfMeasureAndASplitSpine
open Catalog

def paragraph13 : List String := ["דיקא", "נמי", "דקתני", "דומיא", "דעיר", "הנדחת", "שמע", "מינה:"]
def paragraph15 : List String := ["ונסדק", "כשר", "והתניא", "לולב", "כפוף"]
def context31bp11 : List String := ["של", "אשרה", "ושל", "עיר", "הנדחת:", "ושל", "אשרה", "פסול", "והאמר", "רבא", "לולב", "של", "ע\"ז", "לא", "יטול", "ואם", "נטל", "כשר"]
def context31bp12 : List String := ["הכא", "באשרה", "דמשה", "עסקינן", "דכתותי", "מיכתת", "שיעוריה"]
def context31bp14 : List String := ["נקטם", "ראשו:", "אמר", "רב", "הונא", "לא", "שנו", "אלא", "נקטם", "אבל", "נסדק", "כשר"]
def context32ap1 : List String := ["קווץ", "סדוק", "עקום", "דומה", "למגל", "פסול", "חרות", "פסול", "דומה", "לחרות", "כשר", "אמר", "רב", "פפא", "דעביד", "כהימנק"]
def words : List String := paragraph13 ++ paragraph15

def sufficient (destroy : Bool) (length limit : Nat) :=
  decide (limit ≤ if destroy then 0 else length)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context31bp11.drop 8).take 2 = ["והאמר", "רבא"]) else
  if p = «moses» then decide ((context31bp12.drop 1).take 2 = ["באשרה", "דמשה"]) else
  if p = «rav-huna» then decide ((context31bp14.drop 2).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rav-pappa» then decide ((context32ap1.drop 11).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem requiredDestruction (n m : Nat) :
    (inPassage «rava» = true ∧
     inPassage «moses» = true ∧
     (context31bp12.drop 4).take 3 = ["דכתותי", "מיכתת", "שיעוריה"] ∧
     (words.drop 3).take 5 = ["דומיא", "דעיר", "הנדחת", "שמע", "מינה:"]) ∧
    (0 < m → (sufficient true n m ≠ sufficient false n m ↔ m ≤ n)) := by
  refine ⟨by decide, ?_⟩
  simp [sufficient] <;> omega

theorem differentSplits (split fork : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-pappa» = true ∧
     (context32ap1.drop 14).take 2 = ["דעביד", "כהימנק"] ∧
     (words.drop 8).take 5 = ["ונסדק", "כשר", "והתניא", "לולב", "כפוף"]) ∧
    (!split ≠ !(split && fork) ↔ split = true ∧ fork = false) := by
  refine ⟨by decide, ?_⟩
  cases split <;> cases fork <;> decide

end Talmud.LossOfMeasureAndASplitSpine
