import VerifiedTalmud.Catalog
/-! 104a:6. Shmuel used the tenant’s insistence as the test. Ravina holds the landowner as speaker in both cases while allowing a difference between a bare place name and a redundant description. Assume physical indication suffices to identify the plot. A further description as irrigated can then specify the present condition instead of merely identifying the land by its customary name. -/
namespace Talmud.NamingThisIrrigatedField
open Catalog

def words : List String := ["רבינא", "אמר", "אידי", "ואידי", "דא\"ל", "מחכיר", "לחוכר", "מדקאמר", "זה", "מכלל", "דקאי", "בגוה", "עסקינן", "בית", "השלחין", "למה", "ליה", "למימר", "דקאמר", "ליה", "בית", "השלחין", "כדקיימא", "השתא:"]
def context104ap5 : List String := ["אמר", "שמואל", "לא", "קשיא", "הא", "דאמר", "ליה", "מחכיר", "לחוכר", "הא", "דאמר", "ליה", "חוכר", "למחכיר", "אמר", "ליה", "מחכיר", "לחוכר", "שמא", "בעלמא", "א\"ל", "א\"ל", "חוכר", "למחכיר", "קפידא"]
def context104ap3 : List String := ["אם", "אמר", "לו", "חכור", "לי", "שדה", "בית", "השלחין", "זה", "[וכו']:", "ואמאי", "לימא", "ליה", "שמא", "בעלמא", "אמרי", "לך", "מי", "לא", "תניא", "האומר", "לחבירו", "בית", "כור", "עפר", "אני", "מוכר", "לך", "אע\"פ", "שאין", "בו", "אלא", "לתך", "הגיעו", "שלא", "מכר", "לו", "אלא", "שמא", "והוא", "דמתקרי", "בית", "כור"]


def shmuelTest (tenantSpeaks : Bool) := tenantSpeaks
def extraDescription (pointedOut irrigated : Bool) := pointedOut && irrigated

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["רבינא", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((context104ap5.drop 0).take 2 = ["אמר", "שמואל"]) else
  false

theorem speaker (described : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 5 = ["אידי", "ואידי", "דא\"ל", "מחכיר", "לחוכר"]) ∧
    (shmuelTest false = false ∧ (extraDescription true described ≠ shmuelTest false ↔ described = true)) := by
  refine ⟨by decide, ?_⟩
  cases described <;> decide

theorem redundancy (pointed : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (context104ap3.drop 34).take 5 = ["שלא", "מכר", "לו", "אלא", "שמא"] ∧
     (words.drop 7).take 5 = ["מדקאמר", "זה", "מכלל", "דקאי", "בגוה"] ∧
     (words.drop 20).take 4 = ["בית", "השלחין", "כדקיימא", "השתא:"]) ∧
    (extraDescription pointed true ≠ extraDescription pointed false ↔ pointed = true) := by
  refine ⟨by decide, ?_⟩
  cases pointed <;> decide

end Talmud.NamingThisIrrigatedField
