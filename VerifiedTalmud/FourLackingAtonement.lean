import VerifiedTalmud.Catalog
/-! 8b:4–6. The first tanna counts the zav, the zava, the woman after childbirth and the leper; Rabbi Eliezer ben Ya’akov adds the convert and the nazirite. He is left unnamed because the catalog’s two entries for him are not yet told apart. The Hebrew numbering includes the closing line of the previous chapter at 8b:3. First flag: the person is a convert; second: the blood of his offering has been sprinkled. -/
namespace Talmud.FourLackingAtonement
open Catalog

def paragraph4 : List String := ["מתני׳", "ארבעה", "מחוסרי", "כפרה", "וארבעה", "מביאין", "על", "הזדון", "כשוגג"]
def paragraph5 : List String := ["ואלו", "הן", "מחוסרי", "כפרה", "הזב", "והזבה", "והיולדת", "והמצורע"]
def paragraph6 : List String := ["רבי", "אליעזר", "בן", "יעקב", "אומר", "גר", "מחוסר", "כפרה", "עד", "שיזרוק", "עליו", "הדם", "נזיר", "ליינו", "ותגלחתו", "וטומאתו:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev lacking (eliezerView : Bool) : Nat := if eliezerView then 4 + 2 else 4
abbrev mayEatSacred (convert sprinkled : Bool) : Bool := !convert || sprinkled

theorem textualCase  :
    ((words.drop 13).take 4 = ["הזב", "והזבה", "והיולדת", "והמצורע"]) ∧
    (lacking false = 4 ∧ lacking true = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 22).take 7 = ["גר", "מחוסר", "כפרה", "עד", "שיזרוק", "עליו", "הדם"]) ∧
    (mayEatSacred true false = false ∧ mayEatSacred true true = true ∧ mayEatSacred false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FourLackingAtonement
