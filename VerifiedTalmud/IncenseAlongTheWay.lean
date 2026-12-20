import VerifiedTalmud.Catalog
/-! 53a:34. Take the specified market and prohibited incense as given. Model only the censure expressed here. A traveler who encounters the smell is censured by this test exactly upon consenting to enjoy it. In Rabbi Ḥiyya bar Abba’s report from Rabbi Yoḥanan fumigation of clothes supplies a reason to omit a blessing. Contrast the separate question of choosing prohibited enjoyment. Failure of the purpose test determines neither consent nor culpability. -/
namespace Talmud.IncenseAlongTheWay
open Catalog

def words : List String := ["תנו", "רבנן", "היה", "מהלך", "בשוק", "של", "עכו\"ם", "נתרצה", "להריח", "הרי", "זה", "חוטא:"]
def context53ap33 : List String := ["אמר", "ר'", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "המהלך", "בערבי", "שבתות", "בטבריא", "ובמוצאי", "שבתות", "בצפורי", "והריח", "ריח", "אינו", "מברך", "מפני", "שחזקתו", "אינו", "עשוי", "אלא", "לגמר", "בו", "את", "הכלים"]
def context53ap32 : List String := ["אטו", "כולהו", "לכשפים", "מקטרן", "ה\"ל", "מיעוטא", "לכשפים", "ומיעוטא", "נמי", "לגמר", "את", "הכלים", "אשתכח", "רובא", "דלאו", "לריחא", "עביד", "וכל", "רובא", "דלאו", "לריחא", "עביד", "לא", "מברך"]


def blessing (smells madeForScent : Bool) := smells && madeForScent
def fault (smells elects prohibited : Bool) := smells && elects && prohibited

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((context53ap33.drop 2).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context53ap33.drop 6).take 2 = ["רבי", "יוחנן"]) else
  false

theorem choice (sensed choice : Bool) :
    ((words.drop 7).take 5 = ["נתרצה", "להריח", "הרי", "זה", "חוטא:"]) ∧
    ((fault sensed true true ≠ fault sensed false true ↔ sensed = true) ∧ fault true choice true = choice) := by
  refine ⟨by decide, ?_⟩
  cases sensed <;> cases choice <;> decide

theorem separateTests (consent : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context53ap32.drop 18).take 6 = ["רובא", "דלאו", "לריחא", "עביד", "לא", "מברך"] ∧
     (words.drop 2).take 5 = ["היה", "מהלך", "בשוק", "של", "עכו\"ם"]) ∧
    (blessing true false = false ∧ fault true consent false = false ∧ (fault true consent true = true ↔ consent = true)) := by
  refine ⟨by decide, ?_⟩
  cases consent <;> decide

end Talmud.IncenseAlongTheWay
