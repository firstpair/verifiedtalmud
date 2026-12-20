import VerifiedTalmud.Catalog
/-! 80b:10, 80b:11–12. For impure blood, Rabbi Sheila attaches the intent restriction to acquiring impurity, Ravina to sprinkling. Compare the two assignments including both mixed cases. With accidental impurity fixed, allow either order of discovery for the blood. Even where discovery is late, bodily impurity defeats acceptance. This explains why the latter wording can be carried over to the first clause. -/
namespace Talmud.AssigningIntentToTheRightAct
open Catalog

def paragraph10 : List String := ["אלא", "הא", "דקתני", "בין", "בשוגג", "בין", "במזיד", "ה\"ק", "נטמא", "בשוגג", "וזרקו", "בין", "בשוגג", "בין", "במזיד", "הורצה"]
def paragraph11 : List String := ["והא", "דקתני", "דם", "שנזרק", "ואח\"כ", "נודע", "טעמא", "דנזרק", "ואח\"כ", "נודע", "אבל", "נודע", "ואח\"כ", "נזרק", "לא", "הוא", "הדין", "דאפילו", "נודע", "ואח\"כ", "נזרק"]
def paragraph12 : List String := ["והאי", "דקתני", "נזרק", "ואח\"כ", "נודע", "משום", "דבעי", "למתני", "סיפא", "נטמא", "הגוף", "אין", "הציץ", "מרצה", "דאפילו", "נזרק", "ואח\"כ", "נודע", "לא", "קתני", "רישא", "נמי", "נזרק", "ואח\"כ", "נודע:"]
def context80bp8 : List String := ["אמר", "רבינא", "טומאתו", "בין", "בשוגג", "בין", "במזיד", "הורצה", "זריקתו", "בשוגג", "הורצה", "במזיד", "לא", "הורצה"]
def context80bp9 : List String := ["רבי", "שילא", "אמר", "זריקתו", "בין", "בשוגג", "בין", "במזיד", "הורצה", "טומאתו", "בשוגג", "הורצה", "במזיד", "לא", "הורצה"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph12

def accepted (body deliberateImpurity deliberateCast followSheila : Bool) :=
  !body && !(if followSheila then deliberateImpurity else deliberateCast)

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context80bp8.drop 0).take 2 = ["אמר", "רבינא"]) else
  if p = «rabbi-sheila» then decide ((context80bp9.drop 0).take 2 = ["רבי", "שילא"]) else
  false

theorem differentAxes (i c : Bool) :
    (inPassage «rabbi-sheila» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 8).take 8 = ["נטמא", "בשוגג", "וזרקו", "בין", "בשוגג", "בין", "במזיד", "הורצה"]) ∧
    (accepted false i c true ≠ accepted false i c false ↔ i ≠ c) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases c <;> decide

theorem laterDiscovery (b c : Bool) :
    (inPassage «rabbi-sheila» = true ∧
     (words.drop 31).take 6 = ["הוא", "הדין", "דאפילו", "נודע", "ואח\"כ", "נזרק"] ∧
     (words.drop 46).take 5 = ["נטמא", "הגוף", "אין", "הציץ", "מרצה"]) ∧
    (accepted b false c true = accepted b false false true ∧ (accepted b false c true = true ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

end Talmud.AssigningIntentToTheRightAct
