import VerifiedTalmud.Catalog
/-! 67a:3. Restrict the exception to the incitement case just described. Distinguish availability of an exception from need to use it where the regular pair of witnesses already heard the statement. The later clause expressly distinguishes retraction from persistence. Model the latter branch only, holding other requirements fixed. -/
namespace Talmud.ScopeOfTheExceptionalProcedure
open Catalog

def words : List String := ["כל", "חייבי", "מיתות", "שבתורה", "אין", "מכמינין", "עליהם", "חוץ", "מזו"]
def context67ap2 : List String := ["מתני׳", "המסית", "זה", "הדיוט", "והמסית", "את", "ההדיוט", "אמר", "יש", "יראה", "במקום", "פלוני", "כך", "אוכלת", "כך", "שותה", "כך", "מטיבה", "כך", "מריעה"]
def context67ap4 : List String := ["אמר", "לשנים", "הן", "עדיו", "ומביאין", "אותו", "לב\"ד", "וסוקלין", "אותו", "אמר", "לאחד", "הוא", "אומר", "יש", "לי", "חבירים", "רוצים", "בכך"]
def context67ap5 : List String := ["אם", "היה", "ערום", "ואינו", "יכול", "לדבר", "בפניהם", "מכמינין", "לו", "עדים", "אחורי", "הגדר", "והוא", "אומר", "לו", "אמור", "מה", "שאמרת", "ביחוד", "והלה", "אומר", "לו", "והוא", "אומר", "לו", "היאך", "נניח", "את", "אלהינו", "שבשמים", "ונלך", "ונעבוד", "עצים", "ואבנים", "אם", "חוזר", "בו", "הרי", "זה", "מוטב", "ואם", "אמר", "כך", "היא", "חובתנו", "כך", "יפה", "לנו", "העומדין", "מאחורי", "הגדר", "מביאין", "אותו", "לבית", "דין", "וסוקלין", "אותו"]


def exceptionUsed (within ordinaryEvidence : Bool) := within && !ordinaryEvidence
def continues (within retracted : Bool) := within && !retracted

theorem narrowScope (e w : Bool) :
    ((context67ap2.drop 1).take 6 = ["המסית", "זה", "הדיוט", "והמסית", "את", "ההדיוט"] ∧
     (context67ap4.drop 0).take 4 = ["אמר", "לשנים", "הן", "עדיו"] ∧
     (words.drop 0).take 9 = ["כל", "חייבי", "מיתות", "שבתורה", "אין", "מכמינין", "עליהם", "חוץ", "מזו"]) ∧
    (exceptionUsed e w ≠ e ↔ e = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

theorem retraction (e r : Bool) :
    ((context67ap5.drop 34).take 6 = ["אם", "חוזר", "בו", "הרי", "זה", "מוטב"] ∧
     (words.drop 4).take 5 = ["אין", "מכמינין", "עליהם", "חוץ", "מזו"]) ∧
    (continues e r ≠ e ↔ e = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases r <;> decide

end Talmud.ScopeOfTheExceptionalProcedure
