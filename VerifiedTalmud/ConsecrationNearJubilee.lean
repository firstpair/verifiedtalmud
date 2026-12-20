import VerifiedTalmud.Catalog
/-! 24a:13. Rav and Shmuel construe the two-year condition as one for proportional reduction. One year left before the Jubilee gives a valid consecration without that reduction. Here the baraita denies effect even after the act. This records its wording, before the separate amoraic dispute. -/
namespace Talmud.ConsecrationNearJubilee
open Catalog

def words : List String := ["גמ׳", "ורמינהו", "מקדישין", "בין", "לפני", "היובל", "בין", "לאחר", "היובל", "ובשנת", "היובל", "עצמה", "לא", "יקדיש", "ואם", "הקדיש", "אינה", "קדושה"]
def context24ap14 : List String := ["רב", "ושמואל", "דאמרי", "תרוייהו", "אין", "מקדישין", "ליגאל", "בגירוע", "פחות", "משתי", "שנים", "וכיון", "דאין", "מקדישין", "ליגאל", "בגירוע", "פחות", "משתי", "שנים", "יהא", "אדם", "חס", "על", "נכסיו", "ואל", "יקדיש", "פחות", "משתי", "שנים"]
def context24ap12 : List String := ["מתני׳", "אין", "מקדישין", "לפני", "היובל", "פחות", "משתי", "שנים", "ולא", "גואלין", "אחר", "היובל", "פחות", "משנה", "אחת", "אין", "מחשבין", "חדשים", "להקדש", "אבל", "הקדש", "מחשב", "חדשים:"]


def reduced (years : Nat) := decide (2 ≤ years)
def effective (jubilee : Bool) := !jubilee

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context24ap14.drop 0).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((context24ap14.drop 1).take 1 = ["ושמואל"]) else
  false

theorem short (y : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context24ap12.drop 1).take 7 = ["אין", "מקדישין", "לפני", "היובל", "פחות", "משתי", "שנים"] ∧
     (words.drop 2).take 7 = ["מקדישין", "בין", "לפני", "היובל", "בין", "לאחר", "היובל"]) ∧
    (effective false = true ∧ (reduced y = true ↔ 2 ≤ y) ∧ reduced 1 = false) := by
  refine ⟨by decide, ?_⟩
  simp [effective,reduced]

theorem yearItself :
    ((words.drop 9).take 9 = ["ובשנת", "היובל", "עצמה", "לא", "יקדיש", "ואם", "הקדיש", "אינה", "קדושה"]) ∧
    (effective true = false ∧ effective false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConsecrationNearJubilee
