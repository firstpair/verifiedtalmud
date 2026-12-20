import VerifiedTalmud.Catalog
/-! 173a:18, 173a:23. Keep the known sequence of names and priestly status common. Appending the same ancestor leaves a collision, while appending different names separates the records. Repeat as needed without assuming eventual divergence. Rav Naḥman interprets the restriction as priority. Use the qualification discussed with Rabban Shimon ben Gamliel on 173b. A special stipulation helps when the debtor lacks assets. The unconditional guarantor is a separate case. -/
namespace Talmud.FurtherGenerationsForNamesakes
open Catalog

def paragraph18 : List String := ["כיצד", "יעשו", "ישלשו", "כו':", "תנא", "אם", "היו", "שניהם", "כהנים", "יכתבו", "דורות:"]
def paragraph23 : List String := ["מתני׳", "המלוה", "את", "חבירו", "על", "ידי", "ערב", "לא", "יפרע", "מן", "הערב"]
def context172ap13 : List String := ["כיצד", "יעשו", "ישלשו", "ואם", "היו", "משולשין", "יכתבו", "סימן", "ואם", "היו", "מסומנין", "יכתבו", "כהן:"]
def context173bp7 : List String := ["אלא", "אמר", "רב", "נחמן", "מאי", "לא", "יפרע", "מן", "הערב", "לא", "יתבע", "ערב", "תחלה"]
def context173bp1 : List String := ["ואם", "אמר", "לו", "על", "מנת", "שאפרע", "ממי", "שארצה", "יפרע", "מן", "הערב", "רשב\"ג", "אומר", "אם", "יש", "נכסים", "ללוה", "בין", "כך", "ובין", "כך", "לא", "יפרע", "מן", "הערב"]
def context173bp18 : List String := ["חסורי", "מחסרא", "והכי", "קתני", "המלוה", "את", "חבירו", "על", "ידי", "ערב", "לא", "יפרע", "מן", "הערב", "ואם", "אמר", "על", "מנת", "שאפרע", "ממי", "שארצה", "יפרע", "מן", "הערב", "במה", "דברים", "אמורים", "בשאין", "נכסים", "ללוה", "אבל", "יש", "נכסים", "ללוה", "לא", "יפרע", "מן", "הערב", "וקבלן", "אף", "על", "פי", "שיש", "נכסים", "ללוה", "יפרע", "מן", "הקבלן"]
def words : List String := paragraph18 ++ paragraph23

def extendName (lineage : List String) (ancestor : String) := lineage ++ [ancestor]
def firstClaim (stipulated assets unconditional : Bool) :=
  unconditional || (stipulated && !assets)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context173bp7.drop 1).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context173bp1.drop 11).take 2 = ["רשב\"ג", "אומר"]) else
  false

theorem samePriestlyStatus (common : List String) (a b : String) :
    ((context172ap13.drop 3).take 10 = ["ואם", "היו", "משולשין", "יכתבו", "סימן", "ואם", "היו", "מסומנין", "יכתבו", "כהן:"] ∧
     (words.drop 5).take 6 = ["אם", "היו", "שניהם", "כהנים", "יכתבו", "דורות:"]) ∧
    ((extendName common a = extendName common b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  simp [extendName]

theorem ordinaryGuarantor (terms assets : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context173bp18.drop 30).take 8 = ["אבל", "יש", "נכסים", "ללוה", "לא", "יפרע", "מן", "הערב"] ∧
     (words.drop 12).take 10 = ["המלוה", "את", "חבירו", "על", "ידי", "ערב", "לא", "יפרע", "מן", "הערב"]) ∧
    (firstClaim false assets false = false ∧ (firstClaim terms assets false = true ↔ terms = true ∧ assets = false) ∧ firstClaim terms assets true = true) := by
  refine ⟨by decide, ?_⟩
  cases terms <;> cases assets <;> decide

end Talmud.FurtherGenerationsForNamesakes
