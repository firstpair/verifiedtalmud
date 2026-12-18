import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 76b:7-9. Reish Lakish confines the bread dispute to two mixed temperature and closure cases. Rabbi Yose distinguishes barley.
MODEL: True means prohibited for the nonpriest. Restrict to wheat and barley.
-/
namespace Talmud.BreadAndBarrel
open Catalog

def test (v : Person) (hot openBarrel barley : Prop) := (hot ∧ openBarrel) ∨ ((hot ∨ openBarrel) ∧ (v=«rabbi-meir» ∨ (v=«rabbi-yose-b-chalafta» ∧ barley)))

def attribution7 : List String := ["אמר", "רב", "מרי", "כתנאי", "הרודה", "פת", "חמה", "ונתנה", "ע\"פ", "חבית", "יין", "של", "תרומה", "ר\"מ", "אוסר", "ורבי", "יהודה", "מתיר", "ורבי", "יוסי", "מתיר", "בשל", "חיטין", "ואוסר", "בשל", "שעורים", "מפני", "שהשעורים", "שואבות", "מאי", "לאו", "תנאי", "היא", "דמר", "סבר", "ריחא", "לאו", "מילתא", "היא", "ומר", "סבר", "ריחא", "מילתא", "היא"]
def attribution8 : List String := ["ללוי", "ודאי", "תנאי", "היא", "לרב", "נימא", "תנאי", "היא"]
def attribution9 : List String := ["אמר", "לך", "רב", "דכולי", "עלמא", "ריחא", "מילתא", "היא", "לאו", "איתמר", "עלה", "דההיא", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "ריש", "לקיש", "בפת", "חמה", "וחבית", "פתוחה", "דברי", "הכל", "אסור", "בפת", "צוננת", "וחבית", "מגופה", "דברי", "הכל", "מותר", "לא", "נחלקו", "אלא", "בפת", "חמה", "וחבית", "חתומה", "פת", "צוננת", "וחבית", "פתוחה", "והא", "נמי", "כפת", "חמה", "וחבית", "פתוחה", "דמיא"]

def participant (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((attribution7.drop 0).take 3 = ["אמר", "רב", "מרי"]) else
  if p = «levi-b-sisi» then decide ((attribution8.drop 0).take 1 = ["ללוי"]) else
  if p = «rav» then decide ((attribution8.drop 4).take 1 = ["לרב"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((attribution9.drop 13).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution9.drop 18).take 2 = ["ריש", "לקיש"]) else
  false

theorem dispute (h o b : Prop) :
    (participant «rav-mari-b-rachel» = true ∧
     participant «levi-b-sisi» = true ∧
     participant «rav» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    (test «rabbi-meir» h o b ∧ ¬test «rabbi-yehudah-b-ilai» h o b ↔ (h ↔ ¬o)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»]; grind

theorem middle (h o : Prop) :
    (participant «rav-mari-b-rachel» = true ∧
     participant «levi-b-sisi» = true ∧
     participant «rav» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    ((test «rabbi-yose-b-chalafta» h o True ↔ test «rabbi-meir» h o True) ∧ (test «rabbi-yose-b-chalafta» h o False ↔ test «rabbi-yehudah-b-ilai» h o False)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.BreadAndBarrel
