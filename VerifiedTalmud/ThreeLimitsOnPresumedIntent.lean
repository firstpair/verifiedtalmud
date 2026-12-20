import VerifiedTalmud.Catalog
/-! 110b:19, 110b:20, 110b:21. The objection extends Abaye’s reasoning about partial atonement. In the sin-offering case a received rule supplies the outcome even under the proposed presumption of unwillingness. After the owner’s death both offerings are kept from ordinary use. The distinction between death and grazing remains. In this argument the Gemara cites Reish Lakish to reject the proposed presumption of unwillingness at betrothal. Model a premise of the historical argument without generalizing about anyone’s preferences. -/
namespace Talmud.ThreeLimitsOnPresumedIntent
open Catalog

def paragraph19 : List String := ["אלא", "מעתה", "חטאת", "שמתו", "בעליה", "תיפוק", "לחולין", "דאדעתא", "דהכי", "לא", "אפרשה", "אמרי", "חטאת", "שמתו", "בעליה", "הלכתא", "גמירי", "לה", "דלמיתה", "אזלא"]
def paragraph20 : List String := ["אלא", "מעתה", "אשם", "שמתו", "בעליו", "ליפוק", "לחולין", "דאדעתא", "דהכי", "לא", "אפרשיה", "אשם", "נמי", "הלכתא", "גמירי", "לה", "כל", "שבחטאת", "מתה", "באשם", "רועה"]
def paragraph21 : List String := ["אלא", "מעתה", "יבמה", "שנפלה", "לפני", "מוכה", "שחין", "תיפוק", "בלא", "חליצה", "דאדעתא", "דהכי", "לא", "קדשה", "עצמה", "התם", "אנן", "סהדי"]
def context110bp18 : List String := ["נתן", "את", "הכסף", "לאנשי", "משמר", "[וכו']:", "אמר", "אביי", "ש\"מ", "כסף", "מכפר", "מחצה", "דאי", "לא", "מכפר", "הוה", "אמינא", "מהדר", "ליורשין", "מ\"ט", "אדעתא", "דהכי", "לא", "יהב", "ליה"]
def context111ap1 : List String := ["דמינח", "ניחא", "לה", "בכל", "דהו", "כריש", "לקיש", "דאמר", "ר\"ל", "טב", "למיתב", "טן", "דו", "מלמיתב", "ארמלו:"]
def words : List String := paragraph19 ++ paragraph20 ++ paragraph21

inductive Offering where
  | sin | guilt
  deriving DecidableEq
inductive Fate where
  | ordinary | dies | grazes
  deriving DecidableEq
def fate : Offering → Fate
  | .sin => .dies
  | .guilt => .grazes
def withdraw (unwanted fixedRule : Bool) := unwanted && !fixedRule

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context110bp18.drop 6).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context111ap1.drop 5).take 2 = ["כריש", "לקיש"]) else
  false

theorem sinOffering (unwilling : Bool) :
    (inPassage «abaye» = true ∧
     (context110bp18.drop 8).take 4 = ["ש\"מ", "כסף", "מכפר", "מחצה"] ∧
     (words.drop 2).take 3 = ["חטאת", "שמתו", "בעליה"] ∧
     (words.drop 15).take 5 = ["הלכתא", "גמירי", "לה", "דלמיתה", "אזלא"]) ∧
    (withdraw unwilling true = false ∧ fate .sin = .dies ∧ fate .sin ≠ .ordinary) := by
  refine ⟨by decide, ?_⟩
  cases unwilling <;> decide

theorem guiltOffering (kind : Offering) :
    (inPassage «abaye» = true ∧
     (words.drop 22).take 3 = ["אשם", "שמתו", "בעליו"] ∧
     (words.drop 36).take 5 = ["כל", "שבחטאת", "מתה", "באשם", "רועה"]) ∧
    (fate kind ≠ .ordinary ∧ (fate kind = .grazes ↔ kind = .guilt)) := by
  refine ⟨by decide, ?_⟩
  cases kind <;> decide

theorem marriage (fixedRule : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 48).take 11 = ["תיפוק", "בלא", "חליצה", "דאדעתא", "דהכי", "לא", "קדשה", "עצמה", "התם", "אנן", "סהדי"]) ∧
    (withdraw false fixedRule = false ∧ (withdraw true fixedRule = true ↔ fixedRule = false)) := by
  refine ⟨by decide, ?_⟩
  cases fixedRule <;> decide

end Talmud.ThreeLimitsOnPresumedIntent
