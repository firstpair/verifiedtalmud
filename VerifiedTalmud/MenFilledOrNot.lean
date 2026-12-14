import VerifiedTalmud.Catalog
/-! 44a:1–2. Count the pen, the stable and the ship once each. The flags record that men filled the gap and that Rav had ruled like Rabban Gamliel. Since Rav had ruled, the question must concern the unfilled case and Rabbi Eliezer. -/
namespace Talmud.MenFilledOrNot
open Catalog

def paragraph1 : List String := ["או", "אין", "הלכה", "כר\"ג", "או", "דילמא", "בדלא", "מלו", "גברי", "עסקינן", "וקא", "מבעיא", "ליה", "הלכה", "כרבי", "אליעזר", "או", "אין", "הלכה", "כר\"א"]
def paragraph2 : List String := ["פשיטא", "בדלא", "מלו", "גברי", "עסקינן", "דאי", "סלקא", "דעתך", "בדמלו", "גברי", "עסקינן", "מאי", "תיבעי", "ליה", "האמר", "רב", "הלכה", "כר\"ג", "בדיר", "וסהר", "וספינה", "אלא", "ודאי", "בדלא", "מלו", "גברי", "עסקינן", "ודר'", "אליעזר", "קמיבעיא", "ליה"]

def words : List String := paragraph1 ++ paragraph2
abbrev unsettled (filled ravRuled : Bool) := !(filled && ravRuled)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 14).take 2 = ["כרבי", "אליעזר"]) else
  if p = «rav» then decide ((words.drop 34).take 2 = ["האמר", "רב"]) else
  false

theorem textualCase (d s f : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav» = true ∧
     (words.drop 38).take 3 = ["בדיר", "וסהר", "וספינה"]) ∧
    (d = 1 → s = 1 → f = 1 → d + s + f = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav» = true ∧
     (words.drop 20).take 5 = ["פשיטא", "בדלא", "מלו", "גברי", "עסקינן"] ∧
     (words.drop 42).take 5 = ["ודאי", "בדלא", "מלו", "גברי", "עסקינן"]) ∧
    (unsettled f r = false ↔ f = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases r <;> decide

end Talmud.MenFilledOrNot
