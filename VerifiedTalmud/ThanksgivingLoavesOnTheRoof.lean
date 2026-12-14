import VerifiedTalmud.Catalog
/-! 13b:4–7. The first flag marks loaves left overnight, the second the view reported in Rabbi Yannai’s name. They were so many that some were left overnight and disqualified. Rav Adda bar Ahava is not linked: the catalog has two entries of that name. They were valid; they were called disqualified only because no thanksgiving offering had been slaughtered over them. -/
namespace Talmud.ThanksgivingLoavesOnTheRoof
open Catalog

def paragraph4 : List String := ["פסולות", "וכו':", "אמאי", "פסולות", "אמר", "רבי", "חנינא", "מתוך", "שהיו", "מרובות", "נפסלות", "בלינה", "דתניא", "אין", "מביאין", "תודה", "בחג", "המצות", "מפני", "חמץ", "שבה"]
def paragraph5 : List String := ["פשיט'", "אמר", "רב", "אדא", "בר", "אהבה", "הכא", "בי\"ד", "עסקינן", "וקסבר", "אין", "מביאין", "קדשים", "לבית", "הפסול"]
def paragraph6 : List String := ["וכולי", "עלמא", "בשלשה", "עשר", "מייתי", "להו", "ומתוך", "שהן", "מרובות", "נפסלות", "בלינה"]
def paragraph7 : List String := ["משום", "ר'", "ינאי", "אמרו", "כשירות", "היו", "ואלא", "אמאי", "קרי", "להו", "פסולות", "שלא", "נשחט", "עליהן", "הזבח", "ונשחוט", "שאבד", "הזבח"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev invalid (leftOvernight followsYannai : Bool) := leftOvernight && !followsYannai

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 6).take 2 = ["חנינא", "מתוך"]) else
  if p = «rabbi-yannai» then decide ((words.drop 49).take 2 = ["ינאי", "אמרו"]) else
  false

theorem textualCase (l y : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 7).take 5 = ["מתוך", "שהיו", "מרובות", "נפסלות", "בלינה"]) ∧
    (invalid l y = true ↔ (l = true ∧ y = false)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases y <;> decide

theorem consequence (l y : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 51).take 2 = ["כשירות", "היו"]) ∧
    (invalid l true = false ∧ invalid false y = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases y <;> decide

end Talmud.ThanksgivingLoavesOnTheRoof
