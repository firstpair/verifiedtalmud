import VerifiedTalmud.Catalog
/-! 2a:1–5. Record permission for the egg, equal thresholds for leaven and leavened food, permission before slaughter in the disputed earth case, and the after-the-fact covering provision under the mishna’s conditions. Only the last coordinate is constant. Follow Rav Naḥman’s subsequent assignment to Rabbi Shimon and Rabbi Yehuda, coupling newly formed items to the set-aside rule in this explanation. When the hen is itself food, the egg is treated as separated food in the objection. -/
namespace Talmud.ThreeFestivalDisputesAndTheLayingHen
open Catalog

def paragraph1 : List String := ["מתני׳", "ביצה", "שנולדה", "ביום", "טוב", "בית", "שמאי", "אומרים", "תאכל", "ובית", "הלל", "אומרים", "לא", "תאכל", "בית", "שמאי", "אומרים", "שאור", "בכזית", "וחמץ", "בככותבת", "ובית", "הלל", "אומרים", "זה", "וזה", "בכזית"]
def paragraph2 : List String := ["השוחט", "חיה", "ועוף", "ביום", "טוב", "בית", "שמאי", "אומרים", "יחפור", "בדקר", "ויכסה", "ובית", "הלל", "אומרים", "לא", "ישחוט", "אלא", "אם", "כן", "היה", "לו", "עפר", "מוכן", "מבעוד", "יום", "ומודים", "שאם", "שחט", "שיחפור", "בדקר", "ויכסה", "שאפר", "כירה", "מוכן", "הוא:"]
def paragraph3 : List String := ["גמ׳", "במאי", "עסקינן", "אילימא", "בתרנגולת", "העומדת", "לאכילה", "מאי", "טעמייהו", "דבית", "הלל", "אוכלא", "דאפרת", "הוא"]
def paragraph4 : List String := ["אלא", "בתרנגולת", "העומדת", "לגדל", "ביצים"]
def paragraph5 : List String := ["מאי", "טעמייהו", "דבית", "שמאי", "מוקצה", "היא", "ומאי", "קושיא", "דלמא", "בית", "שמאי", "לית", "להו", "מוקצה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
def context2ap7 : List String := ["אמר", "רב", "נחמן", "לעולם", "בתרנגולת", "העומדת", "לגדל", "ביצים", "ודאית", "ליה", "מוקצה", "אית", "ליה", "נולד", "ודלית", "ליה", "מוקצה", "לית", "ליה", "נולד", "בית", "שמאי", "כרבי", "שמעון", "ובית", "הלל", "כרבי", "יהודה"]
def rulings (shammai : Bool) :=
  (shammai, !shammai, shammai, true)
def egg (forFood setAside : Bool) := forFood || !setAside
def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context2ap7.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «shimon-bar-yochai» then decide ((context2ap7.drop 22).take 2 = ["כרבי", "שמעון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context2ap7.drop 26).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    ((words.drop 1).take 4 = ["ביצה", "שנולדה", "ביום", "טוב"] ∧
     (words.drop 17).take 4 = ["שאור", "בכזית", "וחמץ", "בככותבת"] ∧
     (words.drop 43).take 7 = ["אלא", "אם", "כן", "היה", "לו", "עפר", "מוכן"] ∧
     (words.drop 52).take 3 = ["ומודים", "שאם", "שחט"]) ∧
    ((rulings s).1 ≠ (rulings (!s)).1 ∧ (rulings s).2.1 ≠ (rulings (!s)).2.1 ∧ (rulings s).2.2.1 ≠ (rulings (!s)).2.2.1 ∧ (rulings s).2.2.2 = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 66).take 3 = ["בתרנגולת", "העומדת", "לאכילה"] ∧
     (words.drop 79).take 2 = ["לגדל", "ביצים"] ∧
     (words.drop 89).take 6 = ["דלמא", "בית", "שמאי", "לית", "להו", "מוקצה"]) ∧
    (egg f true ≠ egg f false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ThreeFestivalDisputesAndTheLayingHen
