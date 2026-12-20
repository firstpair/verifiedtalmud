import VerifiedTalmud.Catalog
/-! 25a:3. On the reply both prohibitions lack an explicit eating condition. Allowing unusual use to incur the penalty on both sides leaves no distinguishing instance. The objector applies the ordinary-use condition from carcass to meat with milk. Find the exact combination that lets vineyard mixtures be stricter on this test. -/
namespace Talmud.TheVineyardChallengeAndNormalUse
open Catalog

def words : List String := ["ואם", "איתא", "ניפרוך", "מה", "לכלאי", "הכרם", "שכן", "לוקין", "עליהן", "אפילו", "שלא", "כדרך", "הנאתן"]
def context25ap4 : List String := ["ואביי", "תאמר", "במאי", "תאמר", "בבשר", "בחלב", "שאין", "לוקין", "עליו", "אלא", "דרך", "הנאתו", "אטו", "בבשר", "בחלב", "אכילה", "כתיבה", "ביה"]
def context25ap5 : List String := ["ואידך", "דקא", "מותיב", "לה", "סבר", "להכי", "קא", "גמר", "מנבילה", "מה", "נבילה", "דרך", "הנאתה", "אף", "בשר", "בחלב", "דרך", "הנאתו"]


def incurs (usual limited : Bool) := usual || !limited
def stricter (u l : Bool) := incurs u false && !incurs u l

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context25ap4.drop 0).take 1 = ["ואביי"]) else
  false

theorem failedDistinction (u : Bool) :
    (inPassage «abaye» = true ∧
     (context25ap4.drop 12).take 6 = ["אטו", "בבשר", "בחלב", "אכילה", "כתיבה", "ביה"] ∧
     (words.drop 9).take 4 = ["אפילו", "שלא", "כדרך", "הנאתן"]) ∧
    (stricter u false = false ∧ incurs u false = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem borrowedRestriction (u l : Bool) :
    ((context25ap5.drop 9).take 9 = ["מה", "נבילה", "דרך", "הנאתה", "אף", "בשר", "בחלב", "דרך", "הנאתו"] ∧
     (words.drop 3).take 6 = ["מה", "לכלאי", "הכרם", "שכן", "לוקין", "עליהן"]) ∧
    (stricter u l = true ↔ u = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases l <;> decide

end Talmud.TheVineyardChallengeAndNormalUse
