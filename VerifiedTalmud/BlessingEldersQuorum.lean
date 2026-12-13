import VerifiedTalmud.Catalog
/-! 7b:3. Use the count in the elders passage for the wedding blessing and assume everyone counted is eligible. The shortfall gives the least sufficient addition. For a gathering that already meets the stated count, a single departure necessitates a replacement exactly at ten. -/
namespace Talmud.BlessingEldersQuorum
open Catalog

def words : List String := ["גופא", "אמר", "רב", "נחמן", "אמר", "לי", "הונא", "בר", "נתן", "תנא", "מנין", "לברכת", "חתנים", "בעשרה", "שנאמר", "(רות", "ד,", "ב)", "ויקח", "עשרה", "אנשים", "מזקני", "העיר", "ויאמר", "שבו", "פה", "ורבי", "אבהו", "אמר", "מהכא", "(תהלים", "סח,", "כז)", "במקהלות", "ברכו", "אלהים", "ה'", "ממקור", "ישראל"]

def need (present : Nat) := 10 - present

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["רב", "נחמן"]) else
  if p = «rabbi-abahu» then decide ((words.drop 26).take 2 = ["ורבי", "אבהו"]) else
  false

theorem textualCase (n a : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 10).take 4 = ["מנין", "לברכת", "חתנים", "בעשרה"] ∧
     (words.drop 18).take 5 = ["ויקח", "עשרה", "אנשים", "מזקני", "העיר"]) ∧
    (10 ≤ n + a ↔ need n ≤ a) := by
  refine ⟨by decide, ?_⟩
  unfold need
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 19).take 2 = ["עשרה", "אנשים"] ∧
     (words.drop 23).take 3 = ["ויאמר", "שבו", "פה"]) ∧
    (10 ≤ n → (need (n - 1) = 1 ↔ n = 10)) := by
  refine ⟨by decide, ?_⟩
  unfold need
  omega

end Talmud.BlessingEldersQuorum
