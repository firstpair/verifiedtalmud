import VerifiedTalmud.Catalog
/-! 29b:15–16. For Sumkhos a new scroll has the short interval, an old scroll the long one. If the intervals are distinct, the emended uniform short rule differs from his schedule precisely for an old scroll. Testing only one age always conflates two of the three schedules. Testing both distinguishes all three whenever the two intervals differ. -/
namespace Talmud.SumkhosAndTheTwoScrollIntervals
open Catalog

def paragraph15 : List String := ["וכן", "המפקיד", "ס\"ת", "אצל", "חבירו", "גוללו", "כל", "שנים", "עשר", "חדש", "פותחו", "וקורא", "בו", "מאי", "עבידתיה", "גביה", "ותו", "אם", "בשבילו", "פתחו", "אסור", "הא", "אמרת", "פותחו", "וקורא", "בו", "הכי", "קאמר", "אם", "כשהוא", "גוללו", "פותחו", "וקורא", "בו", "מותר", "אם", "בשבילו", "פתחו", "אסור"]
def paragraph16 : List String := ["סומכוס", "אומר", "בחדש", "שלשים", "יום", "בישן", "שנים", "עשר", "חדש", "ר\"א", "בן", "יעקב", "אומר", "אחד", "זה", "ואחד", "זה", "שנים", "עשר", "חדש", "ר\"א", "בן", "יעקב", "היינו", "תנא", "קמא", "אלא", "אימא", "ר'", "אליעזר", "בן", "יעקב", "אומר", "אחד", "זה", "ואחד", "זה", "שלשים", "יום:"]

def words : List String := paragraph15 ++ paragraph16
def frequent (newScroll : Bool) := newScroll
def visits (newScroll : Bool) (short long : Nat) := if frequent newScroll then short else long

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 39).take 1 = ["סומכוס"]) else
  false

theorem textualCase (s l : Nat) (n : Bool) :
    (inPassage «sumkhos» = true ∧
     (words.drop 39).take 9 = ["סומכוס", "אומר", "בחדש", "שלשים", "יום", "בישן", "שנים", "עשר", "חדש"] ∧
     (words.drop 72).take 6 = ["אחד", "זה", "ואחד", "זה", "שלשים", "יום:"]) ∧
    (s ≠ l → (visits n s l ≠ s ↔ n = false)) := by
  refine ⟨by decide, ?_⟩
  intro h; cases n <;> simp [visits, frequent, Ne.symm h]

theorem consequence (s l : Nat) (n : Bool) :
    (inPassage «sumkhos» = true ∧
     (words.drop 5).take 5 = ["גוללו", "כל", "שנים", "עשר", "חדש"] ∧
     (words.drop 62).take 5 = ["היינו", "תנא", "קמא", "אלא", "אימא"] ∧
     (words.drop 72).take 6 = ["אחד", "זה", "ואחד", "זה", "שלשים", "יום:"]) ∧
    (s ≠ l → ((visits n s l = s ∨ visits n s l = l) ∧ (visits true s l,visits false s l) ≠ (s,s) ∧ (visits true s l,visits false s l) ≠ (l,l) ∧ (s,s) ≠ (l,l))) := by
  refine ⟨by decide, ?_⟩
  intro h; cases n <;> simp [visits, frequent, h, Ne.symm h]

end Talmud.SumkhosAndTheTwoScrollIntervals
