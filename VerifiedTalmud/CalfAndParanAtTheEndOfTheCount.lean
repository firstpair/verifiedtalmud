import VerifiedTalmud.Catalog
import VerifiedTalmud.TheFineAndTheMannaTrials
/-! 15b:4. In Rabbi Yehuda’s count the first four categories each contribute two. If the calf and Paran each occur at least once, reaching ten forces each to contribute one. Keep the first eight incidents unchanged and compare the two omissions. -/
namespace Talmud.CalfAndParanAtTheEndOfTheCount
open Catalog

def words : List String := ["בעגל", "כדאיתיה", "במדבר", "פארן", "כדאיתיה"]
def context15ap14 : List String := ["תניא", "אמר", "ר'", "יהודה", "עשר", "נסיונות", "ניסו", "אבותינו", "להקב\"ה", "שנים", "בים", "ושנים", "במים", "שנים", "במן", "שנים", "בשליו", "אחת", "בעגל", "ואחת", "במדבר", "פארן"]


def total (calf paran : Nat) := TheFineAndTheMannaTrials.trials 2 - 2 + calf + paran

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context15ap14.drop 3).take 3 = ["יהודה", "עשר", "נסיונות"]) else
  false

theorem lastTwo (c p : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context15ap14.drop 17).take 5 = ["אחת", "בעגל", "ואחת", "במדבר", "פארן"] ∧
     (words.drop 0).take 5 = ["בעגל", "כדאיתיה", "במדבר", "פארן", "כדאיתיה"]) ∧
    (1 ≤ c → 1 ≤ p → (total c p = 10 ↔ c = 1 ∧ p = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold total TheFineAndTheMannaTrials.trials
  omega

theorem omission :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 3 = ["במדבר", "פארן", "כדאיתיה"]) ∧
    (total 0 1 = 9 ∧ total 1 0 = 9 ∧ total 1 1 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CalfAndParanAtTheEndOfTheCount
