import VerifiedTalmud.Catalog
/-! 70a:22. On the teruma side, even the longer tenure does not supply acquisition of the person. In this limited comparison its duration alone cannot establish entitlement. Hold the Israelite worker otherwise obligated and his person unacquired, as inferred from teruma. Neither type of tenure supplies the proposed reason to exempt him. -/
namespace Talmud.TheSojournerAndTheHiredWorker
open Catalog

def words : List String := ["אלא", "דפסח", "מופני", "האי", "תושב", "ושכיר", "דכתב", "רחמנא", "בפסח", "מאי", "ניהו", "אי", "נימא", "תושב", "ושכיר", "ממש", "משום", "דהוה", "ליה", "תושב", "ושכיר", "איפטר", "ליה", "מפסח", "והא", "קיימא", "לן", "גבי", "תרומה", "דלא", "אכיל"]
def context70ap15 : List String := ["גמ׳", "תניא", "א\"ר", "אלעזר", "מנין", "לערל", "שאין", "אוכל", "בתרומה", "נאמר", "(שמות", "יב,", "מה)", "תושב", "ושכיר", "בפסח", "ונאמר", "(ויקרא", "כב,", "י)", "תושב", "ושכיר", "בתרומה", "מה", "תושב", "ושכיר", "האמור", "בפסח", "ערל", "אסור", "בו", "אף", "תושב", "ושכיר", "האמור", "בתרומה", "ערל", "אסור", "בו"]
def context70ap19 : List String := ["הי", "מופנה", "אי", "דתרומה", "מצרך", "צריכי", "דתניא", "תושב", "זה", "קנוי", "קנין", "עולם", "שכיר", "זה", "קנוי", "קנין", "שנים"]
def context70ap21 : List String := ["אילו", "כן", "הייתי", "אומר", "תושב", "זה", "קנוי", "קנין", "שנים", "אבל", "קנוי", "קנין", "עולם", "אוכל", "בא", "שכיר", "ולימד", "על", "תושב", "שאף", "על", "פי", "שקנוי", "קנין", "עולם", "אין", "אוכל"]
def context70bp1 : List String := ["אלמא", "לא", "קני", "ליה", "רביה", "הכא", "נמי", "לא", "קני", "ליה", "רביה", "אלא", "לאפנויי"]


def acquired (body term : Bool) := body && !term

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((context70ap15.drop 3).take 3 = ["אלעזר", "מנין", "לערל"]) else
  false

theorem bothTermsNeeded (short : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (context70ap19.drop 7).take 10 = ["תושב", "זה", "קנוי", "קנין", "עולם", "שכיר", "זה", "קנוי", "קנין", "שנים"] ∧
     (context70ap21.drop 14).take 5 = ["בא", "שכיר", "ולימד", "על", "תושב"] ∧
     (words.drop 3).take 8 = ["האי", "תושב", "ושכיר", "דכתב", "רחמנא", "בפסח", "מאי", "ניהו"]) ∧
    (acquired false short = false ∧ acquired true short ≠ acquired false short ↔ short = false) := by
  refine ⟨by decide, ?_⟩
  cases short <;> decide

theorem noPersonalExemption (years owed : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (context70bp1.drop 5).take 8 = ["הכא", "נמי", "לא", "קני", "ליה", "רביה", "אלא", "לאפנויי"] ∧
     (words.drop 16).take 8 = ["משום", "דהוה", "ליה", "תושב", "ושכיר", "איפטר", "ליה", "מפסח"]) ∧
    ((!acquired false years && owed) = owed) := by
  refine ⟨by decide, ?_⟩
  cases years <;> cases owed <;> decide

end Talmud.TheSojournerAndTheHiredWorker
