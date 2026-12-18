import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 106b:1–3. The court gives him fitting advice, as “the elders of his city shall speak to him”. The first flag is that the speaker is a judge; the second that Rabbi Yehuda’s view governs. The first tanna: the judges, not the students. Rabbi Yehuda: all who stand there. The first flag is that the speaker is a judge; the second that Rabbi Yehuda’s view governs. -/
namespace Talmud.UnderTheElaTreeInEitam
open Catalog

def paragraph1 : List String := ["מתני׳", "מצות", "חליצה", "בא", "הוא", "ויבמתו", "לבית", "דין", "והן", "משיאין", "לו", "עצה", "ההוגנת", "לו", "שנאמר", "(דברים", "כה,", "ח)", "וקראו", "לו", "זקני", "עירו", "ודברו", "אליו"]
def paragraph2 : List String := ["והיא", "אומרת", "מאן", "יבמי", "להקים", "לאחיו", "שם", "בישראל", "לא", "אבה", "יבמי", "והוא", "אומר", "לא", "חפצתי", "לקחתה", "ובלשון", "הקדש", "היו", "אומרים", "ונגשה", "יבמתו", "אליו", "לעיני", "הזקנים", "וחלצה", "נעלו", "מעל", "רגלו", "וירקה", "בפניו", "רוק", "הנראה", "לדיינים", "וענתה", "ואמרה", "ככה", "יעשה", "לאיש", "אשר", "לא", "יבנה", "את", "בית", "אחיו", "עד", "כאן", "היו", "מקרין"]
def paragraph3 : List String := ["וכשהקרא", "רבי", "הורקנוס", "תחת", "האלה", "בכפר", "עיטם", "וגמר", "את", "כל", "הפרשה", "הוחזקו", "להיות", "גומרין", "כל", "הפרשה", "ונקרא", "שמו", "בישראל", "בית", "חלוץ", "הנעל", "מצוה", "בדיינין", "ולא", "מצוה", "בתלמידים", "רבי", "יהודה", "אומר", "מצוה", "על", "כל", "העומדים", "שם", "לומר", "חלוץ", "הנעל:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev recites (judge yehudaView : Bool) : Bool := judge || yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 100).take 2 = ["רבי", "יהודה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «hyrkanus-kefar-eitam» then decide ((paragraph3.drop 1).take 2 = ["רבי", "הורקנוס"]) else
  false

theorem textualCase (y : Bool) :
    (participant «hyrkanus-kefar-eitam» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 6 = ["והן", "משיאין", "לו", "עצה", "ההוגנת", "לו"]) ∧
    (recites true y = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (participant «hyrkanus-kefar-eitam» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 103).take 6 = ["מצוה", "על", "כל", "העומדים", "שם", "לומר"]) ∧
    (recites false true = true ∧ recites false false = false ∧ recites true y = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.UnderTheElaTreeInEitam
