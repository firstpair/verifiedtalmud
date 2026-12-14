import VerifiedTalmud.Catalog
/-! 32b:13–14. The Mishna requires the greater part of one organ in a bird and of two in an animal. Rabbi Yoḥanan and Reish Lakish apply the second measure to the daily offering. The flag records that the High Priest himself performs it. -/
namespace Talmud.MajorityOfTwoOrgans
open Catalog

def paragraph13 : List String := ["וכן", "אמר", "ר'", "יוחנן", "ברוב", "שנים", "ואף", "ריש", "לקיש", "סבר", "ברוב", "שנים", "דאמר", "ריש", "לקיש", "וכי", "מאחר", "ששנינו", "רובו", "של", "אחד", "כמוהו", "למה", "שנינו", "רוב", "אחד", "בעוף", "ורוב", "שנים", "בבהמה", "לפי", "ששנינו", "הביאו", "לו", "את", "התמיד", "קרצו", "ומירק", "אחר", "שחיטה", "על", "ידו", "וקיבל", "את", "הדם", "וזרקו", "יכול", "לא", "מירק", "יהא", "פסול"]
def paragraph14 : List String := ["יכול", "לא", "מירק", "יהא", "פסול", "אם", "כן", "הויא", "ליה", "עבודה", "באחר", "(ותנן)", "כל", "עבודות", "יום", "הכפורים", "אינן", "כשרות", "אלא", "בו", "הכי", "קאמר", "יכול", "יהא", "פסול", "מדרבנן"]

def words : List String := paragraph13 ++ paragraph14
abbrev valid (byHighPriest : Bool) := byHighPriest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 7).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (b a : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 24).take 6 = ["רוב", "אחד", "בעוף", "ורוב", "שנים", "בבהמה"]) ∧
    (b = 1 → a = 2 → b < a ∧ a = 2 * b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 63).take 8 = ["כל", "עבודות", "יום", "הכפורים", "אינן", "כשרות", "אלא", "בו"]) ∧
    (valid h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.MajorityOfTwoOrgans
