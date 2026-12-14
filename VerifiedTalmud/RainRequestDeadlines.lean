import VerifiedTalmud.Catalog
/-! 4b:3. Assume Passover ends on the twenty-first of Nisan and Nisan has thirty days. Neither figure is stated in the paragraph. Number days within Nisan and assume only that Passover ends within the month. -/
namespace Talmud.RainRequestDeadlines
open Catalog

def words : List String := ["ורמינהו", "עד", "מתי", "שואלין", "את", "הגשמים", "ר'", "יהודה", "אומר", "עד", "שיעבור", "הפסח", "ר'", "מאיר", "אומר", "עד", "שיעבור", "ניסן"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 1 = ["יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 13).take 1 = ["מאיר"]) else
  false

theorem textualCase (p n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 3 = ["עד", "שיעבור", "הפסח"] ∧
     (words.drop 15).take 3 = ["עד", "שיעבור", "ניסן"]) ∧
    (p = 21 → n = 30 → n - p = 9) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p n d : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 5 = ["עד", "מתי", "שואלין", "את", "הגשמים"]) ∧
    (p ≤ n → d ≤ p → d ≤ n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RainRequestDeadlines
