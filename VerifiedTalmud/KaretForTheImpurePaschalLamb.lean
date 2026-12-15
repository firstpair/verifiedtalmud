import VerifiedTalmud.Catalog
/-! 95b:10–11. The first flag says the view is Rabbi Eliezer’s, the second that the act is entering the Temple rather than eating. Eating is exempt from karet on every view. He exempts them even for entering the Temple; the first tanna does not. -/
namespace Talmud.KaretForTheImpurePaschalLamb
open Catalog

def paragraph10 : List String := ["מתני׳", "הפסח", "שבא", "בטומאה", "לא", "יאכלו", "ממנו", "זבין", "וזבות", "נדות", "ויולדות", "ואם", "אכלו", "פטורין", "מכרת"]
def paragraph11 : List String := ["ור'", "אליעזר", "פוטר", "אף", "על", "ביאת", "מקדש:"]

def words : List String := paragraph10 ++ paragraph11
abbrev karetFor (eliezer entering : Bool) : Bool := entering && !eliezer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 16).take 2 = ["אליעזר", "פוטר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 4 = ["ואם", "אכלו", "פטורין", "מכרת"]) ∧
    (karetFor e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 17).take 4 = ["פוטר", "אף", "על", "ביאת"]) ∧
    (karetFor true n = false ∧ karetFor false true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.KaretForTheImpurePaschalLamb
