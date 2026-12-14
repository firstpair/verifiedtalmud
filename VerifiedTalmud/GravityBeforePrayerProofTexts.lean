import VerifiedTalmud.Catalog
/-! 30b:16–19. The first flag says the verse describes a special person, the second that the verse can be read plainly in another sense. Hannah was exceptionally embittered, so her prayer proves nothing general; the same rejection meets Rabbi Yosei son of Rabbi Ḥanina’s verse about David. Rabbi Yehoshua ben Levi’s verse speaks of worship in general, yet “in the beauty of holiness” can be read literally, as Rav Yehuda adorned himself before praying. Rav Naḥman bar Yitzḥak’s verse “Serve the Lord with fear” has neither defect, and the Gemara accepts it. -/
namespace Talmud.GravityBeforePrayerProofTexts
open Catalog

def paragraph16 : List String := ["ממאי", "דילמא", "חנה", "שאני", "דהות", "מרירא", "לבא", "טובא"]
def paragraph17 : List String := ["אלא", "א\"ר", "יוסי", "בר'", "חנינא", "מהכא", "(תהלים", "ה,", "ח)", "ואני", "ברב", "חסדך", "אבא", "ביתך", "אשתחוה", "אל", "היכל", "קדשך", "ביראתך"]
def paragraph18 : List String := ["ממאי", "דילמא", "דוד", "שאני", "דהוה", "מצער", "נפשיה", "ברחמי", "טובא", "אלא", "אמר", "ר'", "יהושע", "בן", "לוי", "מהכא", "(תהלים", "כט,", "ב)", "השתחוו", "לה'", "בהדרת", "קדש", "אל", "תקרי", "בהדרת", "אלא", "בחרדת"]
def paragraph19 : List String := ["ממאי", "דילמא", "לעולם", "אימא", "לך", "הדרת", "ממש", "כי", "הא", "דרב", "יהודה", "הוה", "מציין", "נפשיה", "והדר", "מצלי", "אלא", "א\"ר", "נחמן", "בר", "יצחק", "מהכא", "(תהלים", "ב,", "יא)", "עבדו", "את", "ה'", "ביראה", "וגילו", "ברעדה"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev provesGravity (specialPerson plainReading : Bool) : Bool := !specialPerson && !plainReading

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 10).take 3 = ["יוסי", "בר'", "חנינא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 38).take 4 = ["ר'", "יהושע", "בן", "לוי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 64).take 3 = ["דרב", "יהודה", "הוה"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 73).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 1).take 7 = ["דילמא", "חנה", "שאני", "דהות", "מרירא", "לבא", "טובא"]) ∧
    (provesGravity true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 57).take 5 = ["לעולם", "אימא", "לך", "הדרת", "ממש"]) ∧
    (provesGravity false true = false ∧ provesGravity false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GravityBeforePrayerProofTexts
