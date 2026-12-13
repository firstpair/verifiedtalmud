import VerifiedTalmud.Catalog
import VerifiedTalmud.PurchasedFieldReading
/-! 26b:1–3. All twenty-two words of the quoted distinction between ancestral and purchased tenure repeat the teaching cited by Abaye for Rabbi Eliezer on the preceding side. The two names come from that earlier proof. Import the scope result in the earlier discussion. If both forms of redemption would be open in the first Jubilee, the restrictive reading cannot describe that Jubilee. This reconstructs the proposed inference, without adopting its conclusion as final. -/
namespace Talmud.TheRepeatedPurchasedFieldArgument
open Catalog

def paragraph1 : List String := ["איבעיא", "להו", "בעלים", "ביובל", "שני", "כאחר", "דמו", "או", "לא"]
def paragraph2 : List String := ["תא", "שמע", "(ויקרא", "כז,", "כ)", "לא", "יגאל", "יכול", "לא", "תהא", "נגאלת", "שתהא", "לפניו", "כשדה", "מקנה", "ת\"ל", "עוד", "לכמות", "שהיתה", "אינה", "נגאלת", "אבל", "נגאלת", "שתהא", "לפניו", "כשדה", "מקנה"]
def paragraph3 : List String := ["אימת", "אילימא", "ביובל", "ראשון", "אמאי", "אינה", "נגאלת", "אחוזה", "נמי", "הויא", "אלא", "פשיטא", "ביובל", "שני"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def prior := PurchasedFieldReading.words.drop 13

theorem textualCase  :
    ((words.drop 14).take 6 = ["לא", "יגאל", "יכול", "לא", "תהא", "נגאלת"] ∧
     (words.drop 26).take 4 = ["לכמות", "שהיתה", "אינה", "נגאלת"] ∧
     (words.drop 30).take 6 = ["אבל", "נגאלת", "שתהא", "לפניו", "כשדה", "מקנה"]) ∧
    ((words.drop 14).take 22 = prior ∧ PurchasedFieldReading.reading «abaye» «rabbi-eliezer-b-hyrcanus» true = ["אינה","נגאלת"]) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, PurchasedFieldReading.contrast.1⟩

theorem consequence (first : Prop) :
    ((words.drop 36).take 4 = ["אימת", "אילימא", "ביובל", "ראשון"] ∧
     (words.drop 43).take 7 = ["אחוזה", "נמי", "הויא", "אלא", "פשיטא", "ביובל", "שני"]) ∧
    ((first → ∀ o, "אינה" ∉ PurchasedFieldReading.reading «abaye» «rabbi-eliezer-b-hyrcanus» o) → ¬ first) := by
  refine ⟨by decide, ?_⟩
  intro h hf; exact h hf true ((PurchasedFieldReading.scope true).2 rfl)

end Talmud.TheRepeatedPurchasedFieldArgument
