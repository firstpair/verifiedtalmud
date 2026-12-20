import VerifiedTalmud.Catalog
/-! 11a:19. Coordinates are diverse kinds and Shabbat. Compare Reish Lakish’s own double permission with the narrower ruling transmitted from Rabbi Yehuda son of Rabbi Ḥanina. The attribution distinction removes a personal inconsistency even with identical geometry. Follow the answer retaining side attachment for both and varying the width. Up to ten the distinction between diverse kinds and Shabbat survives, beyond ten both uses fail. -/
namespace Talmud.TheTwoReportsOnVines
open Catalog

def words : List String := ["ורמי", "דר'", "יוחנן", "אדר'", "יוחנן", "ורמי", "דריש", "לקיש", "אדריש", "לקיש", "דאמר", "ריש", "לקיש", "משום", "ר'", "יהודה", "בר'", "חנינא"]
def context11ap14 : List String := ["ואמר", "ר\"ל", "כדרך", "שהתירו", "לו", "לענין", "כלאים", "כך", "התירו", "לו", "לענין", "שבת", "ר'", "יוחנן", "אמר", "לכלאים", "התירו", "לו", "לענין", "שבת", "לא", "התירו", "לו"]
def context11bp1 : List String := ["פיאה", "מותרת", "לענין", "כלאים", "אבל", "לא", "לשבת", "ור'", "יוחנן", "אמר", "כמחיצות", "לשבת", "דלא", "כך", "מחיצות", "לכלאים", "דלא"]
def context11bp2 : List String := ["בשלמא", "דריש", "לקיש", "אדר\"ל", "לא", "קשיא", "הא", "דידיה", "הא", "דרביה", "אלא", "דרבי", "יוחנן", "אדר'", "יוחנן", "קשיא"]
def context11bp4 : List String := ["לעולם", "אידי", "ואידי", "מן", "הצד", "התם", "בעשר", "הכא", "ביותר", "מעשר"]


def conflict (sameVoice sameSetup : Bool) (x y : Bool × Bool) := sameVoice && sameSetup && x != y
def lateral (width : Nat) := (decide (width ≤ 10),false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["אדר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 10).take 3 = ["דאמר", "ריש", "לקיש"]) else
  if p = «rabbi-yehuda-b-rabbi-hanina» then decide ((words.drop 13).take 5 = ["משום", "ר'", "יהודה", "בר'", "חנינא"]) else
  false

theorem attribution (own : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehuda-b-rabbi-hanina» = true ∧
     (context11bp1.drop 0).take 7 = ["פיאה", "מותרת", "לענין", "כלאים", "אבל", "לא", "לשבת"] ∧
     (context11bp2.drop 6).take 4 = ["הא", "דידיה", "הא", "דרביה"] ∧
     (words.drop 5).take 5 = ["ורמי", "דריש", "לקיש", "אדריש", "לקיש"] ∧
     (words.drop 13).take 5 = ["משום", "ר'", "יהודה", "בר'", "חנינא"]) ∧
    (conflict own true (true,true) (true,false) = own) := by
  refine ⟨by decide, ?_⟩
  cases own <;> decide

theorem width (w : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context11ap14.drop 15).take 8 = ["לכלאים", "התירו", "לו", "לענין", "שבת", "לא", "התירו", "לו"] ∧
     (context11bp1.drop 0).take 7 = ["פיאה", "מותרת", "לענין", "כלאים", "אבל", "לא", "לשבת"] ∧
     (context11bp4.drop 5).take 5 = ["התם", "בעשר", "הכא", "ביותר", "מעשר"] ∧
     (words.drop 0).take 5 = ["ורמי", "דר'", "יוחנן", "אדר'", "יוחנן"]) ∧
    (lateral 10 = (true,false) ∧ (lateral w = (false,false) ↔ 10 < w)) := by
  refine ⟨by decide, ?_⟩
  simp [lateral]

end Talmud.TheTwoReportsOnVines
