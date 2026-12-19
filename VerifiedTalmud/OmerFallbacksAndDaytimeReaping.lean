import VerifiedTalmud.Catalog
/-! 72a:4–8. Apply the same priority separately to standing grain versus sheaves and fresh versus dry grain. The repeated command also supplies exceptional cases of timing, Shabbat and impurity. Rabba at 72a:9 attributes the permissive after-the-fact reading to Rabbi and the night-only reading to Rabbi Elazar son of Rabbi Shimon. Both accept the whole night. -/
namespace Talmud.OmerFallbacksAndDaytimeReaping
open Catalog

def paragraph4 : List String := ["מצות", "העומר", "להביא", "מן", "הקמה:", "תנו", "רבנן", "(ויקרא", "ב,", "יד)", "ואם", "תקריב", "מנחת", "בכורים", "מה", "תלמוד", "לומר", "לפי", "שמצות", "העומר", "להביא", "מן", "הקמה", "מנין", "שאם", "לא", "מצא", "מן", "הקמה", "יביא", "מן", "העומרין", "תלמוד", "לומר", "תקריב"]
def paragraph5 : List String := ["דבר", "אחר", "תקריב", "לפי", "שמצוה", "להביא", "מן", "הלח", "ומנין", "שאם", "לא", "מצא", "מן", "הלח", "יביא", "מן", "היבש", "תלמוד", "לומר", "תקריב", "דבר", "אחר", "תקריב", "לפי", "שמצותו", "לקצור", "בלילה", "מנין", "שאם", "נקצר", "ביום", "כשר", "(תלמוד", "לאמר", "תקריב)"]
def paragraph6 : List String := ["ודוחה", "את", "השבת", "תלמוד", "לאמר", "תקריב", "תקריב", "כל", "שהוא", "תקריב", "מכל", "מקום", "תקריב", "ואפילו", "בשבת", "תקריב", "ואפילו", "בטומאה:"]
def paragraph7 : List String := ["נקצר", "ביום", "כשר:", "והתנן", "כל", "הלילה", "כשר", "לקצירת", "העומר", "ולהקטיר", "חלבים", "ואברים", "זה", "הכלל", "דבר", "שמצותו", "כל", "היום", "כשר", "כל", "היום", "דבר", "שמצותו", "בלילה", "כשר", "כל", "הלילה"]
def paragraph8 : List String := ["קתני", "לילה", "דומיא", "דיום", "מה", "דיום", "בלילה", "לא", "אף", "דלילה", "ביום", "נמי", "לא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
def context72ap9 : List String := ["אמר", "רבה", "לא", "קשיא", "הא", "רבי", "והא", "ר'", "אלעזר", "בר'", "שמעון", "דתניא", "היה", "עומד", "ומקריב", "מנחת", "העומר", "ונטמאת", "אם", "יש", "אחרת", "אומר", "לו", "הבא", "אחרת", "תחתיה", "ואם", "לאו", "אומר", "לו", "הוי", "פקח", "ושתוק", "דברי", "רבי"]
def choose (preferred alternative : Bool) : Option Bool :=
  if preferred then some true else if alternative then some false else none
def reaping (allowDay night : Bool) := night || allowDay
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context72ap9.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «rabi» then decide ((context72ap9.drop 4).take 2 = ["הא", "רבי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((context72ap9.drop 7).take 4 = ["ר'", "אלעזר", "בר'", "שמעון"]) else
  false

theorem textualCase (p a : Bool) :
    ((words.drop 21).take 2 = ["מן", "הקמה"] ∧
     (words.drop 29).take 3 = ["יביא", "מן", "העומרין"] ∧
     (words.drop 41).take 2 = ["מן", "הלח"] ∧
     (words.drop 49).take 3 = ["יביא", "מן", "היבש"] ∧
     (words.drop 64).take 3 = ["נקצר", "ביום", "כשר"] ∧
     (words.drop 82).take 6 = ["תקריב", "ואפילו", "בשבת", "תקריב", "ואפילו", "בטומאה:"]) ∧
    ((choose p a = some false ↔ p = false ∧ a = true) ∧ (choose p a = none ↔ p = false ∧ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

theorem consequence (night : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 88).take 3 = ["נקצר", "ביום", "כשר:"] ∧
     (words.drop 92).take 5 = ["כל", "הלילה", "כשר", "לקצירת", "העומר"] ∧
     (words.drop 119).take 9 = ["מה", "דיום", "בלילה", "לא", "אף", "דלילה", "ביום", "נמי", "לא"]) ∧
    (reaping true night ≠ reaping false night ↔ night = false) := by
  refine ⟨by decide, ?_⟩
  cases night <;> decide

end Talmud.OmerFallbacksAndDaytimeReaping
