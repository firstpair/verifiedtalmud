import VerifiedTalmud.Catalog
/-! 79b:1, 79b:7–8, 79b:9. The next line of the argument spans the page. In this limited reconstruction the visible match establishes a common maternal kind and the paternal side raises no separate issue. Either premise alone is insufficient for this route. The comparison with Ḥananya and the Rabbis does not by itself decide how to read a partly domestic animal. In the proposed analysis of Rabbi Eliezer and the Sages, the dispute about paternal descent has an effect only given the separate inclusion of part. Isolate the case with no certain wild status. Model the rule for covering blood by requiring certainty on a Festival in this scenario. The uncertainty identified in the reply then distinguishes the Festival from an ordinary day. -/
namespace Talmud.SignsPaternityAndPartialDescent
open Catalog

def paragraph1 : List String := ["וסימנין", "דאורייתא"]
def paragraph7 : List String := ["וליפלוג", "בחוששין", "לזרע", "האב", "בפלוגתא", "דחנניה", "ורבנן"]
def paragraph8 : List String := ["אי", "פליגי", "בההיא", "הוה", "אמינא", "בהא", "אפילו", "רבנן", "מודו", "דשה", "ואפילו", "מקצת", "שה", "לא", "אמרי'", "קמ\"ל"]
def paragraph9 : List String := ["והא", "דתנן", "כוי", "אין", "שוחטין", "אותו", "ביו\"ט", "ואם", "שחטו", "אין", "מכסין", "את", "דמו"]
def context79ap13 : List String := ["אמר", "ליה", "ר'", "אבא", "לשמעיה", "אי", "מעיילת", "לי", "כודנייתא", "בריספק", "עיין", "להנך", "דדמיין", "להדדי", "ועייל", "לי", "אלמא", "קסבר", "אין", "חוששין", "לזרע", "האב"]
def context79bp6 : List String := ["רבנן", "סברי", "חוששין", "לזרע", "האב", "ושה", "ואפילו", "מקצת", "שה", "ורבי", "אליעזר", "סבר", "אין", "חוששין", "לזרע", "האב", "ושה", "ואפילו", "מקצת", "שה", "לא", "אמרינן"]
def context79bp12 : List String := ["לעולם", "בצבי", "הבא", "על", "התיישה", "ורבנן", "ספוקי", "מספקא", "להו", "אי", "חוששין", "לזרע", "האב", "אי", "אין", "חוששין"]
def words : List String := paragraph1 ++ paragraph7 ++ paragraph8 ++ paragraph9

def matched (signs excludeFather : Bool) := signs && excludeFather
def inclusion (paternal partialKind : Bool) := paternal && partialKind
def covered (certainWild uncertain festival : Bool) := certainWild || (uncertain && !festival)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((context79ap13.drop 3).take 1 = ["אבא"]) else
  if p = «hananyah» then decide ((words.drop 7).take 1 = ["דחנניה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context79bp6.drop 9).take 2 = ["ורבי", "אליעזר"]) else
  false

theorem pairing (reliable maternal : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (context79ap13.drop 10).take 4 = ["עיין", "להנך", "דדמיין", "להדדי"] ∧
     (words.drop 0).take 2 = ["וסימנין", "דאורייתא"]) ∧
    ((matched reliable maternal = true ↔ reliable = true ∧ maternal = true) ∧ matched reliable false = false) := by
  refine ⟨by decide, ?_⟩
  cases reliable <;> cases maternal <;> decide

theorem independentPremise (partKind paternal : Bool) :
    (inPassage «hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context79bp6.drop 5).take 4 = ["ושה", "ואפילו", "מקצת", "שה"] ∧
     (words.drop 6).take 3 = ["בפלוגתא", "דחנניה", "ורבנן"] ∧
     (words.drop 15).take 9 = ["אפילו", "רבנן", "מודו", "דשה", "ואפילו", "מקצת", "שה", "לא", "אמרי'"]) ∧
    ((inclusion true partKind ≠ inclusion false partKind ↔ partKind = true) ∧ inclusion paternal false = false) := by
  refine ⟨by decide, ?_⟩
  cases partKind <;> cases paternal <;> decide

theorem doubt (doubtful : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context79bp12.drop 5).take 4 = ["ורבנן", "ספוקי", "מספקא", "להו"] ∧
     (words.drop 27).take 11 = ["כוי", "אין", "שוחטין", "אותו", "ביו\"ט", "ואם", "שחטו", "אין", "מכסין", "את", "דמו"]) ∧
    (covered false doubtful false ≠ covered false doubtful true ↔ doubtful = true) := by
  refine ⟨by decide, ?_⟩
  cases doubtful <;> decide

end Talmud.SignsPaternityAndPartialDescent
