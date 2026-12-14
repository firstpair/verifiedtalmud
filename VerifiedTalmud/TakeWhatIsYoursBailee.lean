import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 81a:3–4. 2 is a paid bailee, 1 an unpaid bailee, 0 none. One might think that after “take what is yours” he is no bailee at all; the mishna says he is still an unpaid bailee. Following Rav Ḥisda’s view that “I have finished it” also makes him an unpaid bailee, the craftsman is a paid bailee only before either event. -/
namespace Talmud.TakeWhatIsYoursBailee
open Catalog

def paragraph3 : List String := ["טול", "את", "שלך", "אצטריכא", "ליה", "סלקא", "דעתך", "אמינא", "שומר", "חנם", "נמי", "לא", "הוי", "קמ\"ל"]
def paragraph4 : List String := ["איכא", "דאמרי", "אמר", "רב", "נחמן", "בר", "פפא", "אף", "אנן", "נמי", "תנינא", "וכולן", "שאמרו", "טול", "את", "שלך", "והבא", "מעות", "שומר", "חנם", "מאי", "לאו", "הוא", "הדין", "גמרתיו", "לא", "טול", "את", "שלך", "שאני"]

def words : List String := paragraph3 ++ paragraph4
abbrev bailee (finished saidTakeYours : Bool) : Nat := if saidTakeYours || finished then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-pappa» then decide ((words.drop 18).take 3 = ["נחמן", "בר", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-pappa» = true ∧
     (words.drop 0).take 5 = ["טול", "את", "שלך", "אצטריכא", "ליה"]) ∧
    (bailee false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-nahman-b-pappa» = true ∧
     (words.drop 25).take 9 = ["וכולן", "שאמרו", "טול", "את", "שלך", "והבא", "מעות", "שומר", "חנם"]) ∧
    (bailee a b = 2 ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TakeWhatIsYoursBailee
