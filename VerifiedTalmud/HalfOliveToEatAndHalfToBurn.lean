import VerifiedTalmud.Catalog
/-! 12b:10–12. The first flag marks Rabbi Eliezer’s view, the second an offering that went out. Rabbi Eliezer (rabbi-eliezer-b-hyrcanus, the Tanna): sprinkling does not help for what went out; Rabbi Akiva holds it does. The first flag marks that the first intention is to eat, the second that the second is to eat. Two eating intentions combine; eating and burning do not, so the offering is valid. -/
namespace Talmud.HalfOliveToEatAndHalfToBurn
open Catalog

def paragraph10 : List String := ["מ\"ט", "דמרצה", "ציץ", "אבל", "יצאת", "לא", "ור'", "אליעזר", "היא", "דאמר", "אין", "זריקה", "מועלת", "ליוצא"]
def paragraph11 : List String := ["ובדין", "הוא", "דאיבעי", "ליה", "למיתני", "נמי", "יצאת", "והאי", "דקתני", "נפרסה", "הא", "קמ\"ל", "דאפי'", "נפרסה", "דאיתיה", "בפנים", "לא", "מהניא", "ליה", "הקטרה", "אבל", "לר\"ע", "דאמר", "זריקה", "מועלת", "ליוצא", "אפי'", "חסרון", "נמי", "מהניא", "ליה", "הקטרה:"]
def paragraph12 : List String := ["מתני׳", "לאכול", "כחצי", "זית", "ולהקטיר", "כחצי", "זית", "כשר", "שאין", "אכילה", "והקטרה", "מצטרפין:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev combine (eatA eatB : Bool) : Bool := eatA && eatB
abbrev sprinklingHelps (eliezerView wentOut : Bool) : Bool := !(eliezerView && wentOut)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 3 = ["ור'", "אליעזר", "היא"]) else
  false

theorem textualCase (e w : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 8 = ["ור'", "אליעזר", "היא", "דאמר", "אין", "זריקה", "מועלת", "ליוצא"]) ∧
    (sprinklingHelps e w = true ↔ (e = false ∨ w = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 47).take 11 = ["לאכול", "כחצי", "זית", "ולהקטיר", "כחצי", "זית", "כשר", "שאין", "אכילה", "והקטרה", "מצטרפין:"]) ∧
    (combine a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HalfOliveToEatAndHalfToBurn
