import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! Rosh Hashanah 22a:2–7. DISPUTE: Rav Hanan reports the
same named ruling while teaching the attributions in reverse.
MODEL: two positions on the pair of relatives, two assignment orders.
Silence is not encoded as assent. -/
namespace Talmud.ReversedRuling
open Catalog

inductive Edition | usual | inverted deriving DecidableEq

def combine (v : Edition) (p : Person) :=
  (v=.usual ∧ p=«shimon-bar-yochai») ∨ (v=.inverted ∧ p=«rabbi-yose-b-chalafta»)

def report (a b c p : Person) :=
  a=«tavi-son-of-mari-tavi» ∧ b=«mar-ukva» ∧ c=«shmuel-(amora)» ∧ p=«shimon-bar-yochai»

def attribution4 : List String := ["גמ׳", "א\"ר", "לוי", "מאי", "טעמא", "דר\"ש", "דכתיב", "(שמות", "יב,", "א)", "ויאמר", "ה'", "אל", "משה", "ואל", "אהרן", "בארץ", "מצרים", "לאמר", "החדש", "הזה", "לכם", "עדות", "זו", "תהא", "כשרה", "בכם"]
def attribution6 : List String := ["א\"ר", "יוסי", "מעשה", "בטוביה", "הרופא", "כו':", "אמר", "רב", "חנן", "בר", "רבא", "הלכתא", "כר\"ש", "א\"ל", "רב", "הונא", "לרב", "חנן", "בר", "רבא", "רבי", "יוסי", "ומעשה", "ואת", "אמרת", "הלכתא", "כר\"ש"]
def attribution7 : List String := ["אמר", "לו", "והא", "זמנין", "סגיאין", "אמרית", "קמיה", "דרב", "הלכתא", "כר\"ש", "ולא", "אמר", "לי", "ולא", "מידי", "א\"ל", "היכי", "תנית", "א\"ל", "אפכא", "א\"ל", "משום", "הכי", "לא", "אמר", "לך", "ולא", "מידי", "אמר", "טבי", "בריה", "דמרי", "טבי", "אמר", "מר", "עוקבא", "אמר", "שמואל", "הלכתא", "כר\"ש:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((attribution4.drop 1).take 2 = ["א\"ר", "לוי"]) else
  if p = «moses» then decide ((attribution4.drop 13).take 1 = ["משה"]) else
  if p = «aaron» then decide ((attribution4.drop 15).take 1 = ["אהרן"]) else
  if p = «rav-hanan-b-rabbah» then decide ((attribution6.drop 7).take 4 = ["רב", "חנן", "בר", "רבא"]) else
  if p = «rav-huna» then decide ((attribution6.drop 14).take 2 = ["רב", "הונא"]) else
  if p = «shimon-bar-yochai» then decide ((attribution7.drop 38).take 2 = ["הלכתא", "כר\"ש:"]) else
  false

theorem opposite (p : Person) (h : p=«shimon-bar-yochai» ∨ p=«rabbi-yose-b-chalafta») :
    (participant «rabbi-levi» = true ∧
     participant «moses» = true ∧
     participant «aaron» = true ∧
     participant «rav-hanan-b-rabbah» = true ∧
     participant «rav-huna» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (combine .usual p ↔ ¬combine .inverted p) := by
  refine ⟨by decide, ?_⟩
  rcases h with rfl|rfl <;> unfold combine <;> decide

theorem swap (v : Edition) :
    (participant «rabbi-levi» = true ∧
     participant «moses» = true ∧
     participant «aaron» = true ∧
     participant «rav-hanan-b-rabbah» = true ∧
     participant «rav-huna» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (combine v «shimon-bar-yochai» ↔ ¬combine v «rabbi-yose-b-chalafta») := by
  refine ⟨by decide, ?_⟩
  cases v <;> unfold combine <;> decide

theorem transmission (p : Person) (h : report «tavi-son-of-mari-tavi» «mar-ukva» «shmuel-(amora)» p) (v : Edition) :
    (participant «shimon-bar-yochai» = true) ∧
    (combine v p ↔ v=.usual) := by
  refine ⟨by decide, ?_⟩
  rw [h.2.2.2]
  cases v <;> unfold combine <;> decide

def teaches (a p : Person) (v : Edition) :=
  a=«rav-hanan-b-rabbah» ∧ p=«shimon-bar-yochai» ∧ v=.inverted

theorem sameName (p : Person) (v : Edition) (h : teaches «rav-hanan-b-rabbah» p v)
    (r : report «tavi-son-of-mari-tavi» «mar-ukva» «shmuel-(amora)» p) :
    (participant «shimon-bar-yochai» = true ∧
     participant «rav-huna» = true) ∧
    (¬combine v p ∧ combine .usual p) := by
  refine ⟨by decide, ?_⟩
  have assignment := fun t => (transmission p r t).2
  simp only [assignment,h.2.2]
  decide

end Talmud.ReversedRuling
