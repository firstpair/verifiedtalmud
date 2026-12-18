import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 19b:12–14. The first flag marks the man inside the wall and the second his burden inside it. Rav Hanina and Rav Hoshaya take it as obvious that once the burden is inside, the walls have taken it in. Rav Hanina is indexed by this exchange. Reading mimmekha as “from your fullness”, the person and all he carries count together. Only when neither he nor his burden is inside is the produce still outside; Rav Pappa’s further case of produce held on a reed stays unresolved. -/
namespace Talmud.ProduceAtTheGateOfJerusalem
open Catalog

def paragraph12 : List String := ["יתיב", "רב", "חנינא", "ורב", "הושעיא", "וקא", "מבעיא", "להו", "אפיתחא", "דירושלים", "מהו", "פשיטא", "הוא", "בחוץ", "ומשאו", "בפנים", "קלטוהו", "מחיצות", "הוא", "בפנים", "ומשאו", "בחוץ", "מהו"]
def paragraph13 : List String := ["תנא", "להו", "ההוא", "סבא", "בדבי", "רבי", "שמעון", "בן", "יוחי", "(דברים", "יד,", "כד)", "כי", "ירחק", "ממך", "המקום", "ממילואך"]
def paragraph14 : List String := ["בעי", "רב", "פפא", "נקיט", "ליה", "בקניא", "מאי", "תיקו"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev countsInside (personInside burdenInside : Bool) := personInside || burdenInside

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 3).take 2 = ["ורב", "הושעיא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 28).take 4 = ["רבי", "שמעון", "בן", "יוחי"]) else
  if p = «rav-pappa» then decide ((words.drop 41).take 2 = ["רב", "פפא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hanina-jerusalem-gate» then decide ((paragraph12.drop 1).take 2 = ["רב", "חנינא"]) else
  false

theorem textualCase (p : Bool) :
    (participant «rav-hanina-jerusalem-gate» = true) ∧
    ((inPassage «rav-hoshaya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 12).take 6 = ["הוא", "בחוץ", "ומשאו", "בפנים", "קלטוהו", "מחיצות"]) ∧
    (countsInside p true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p b : Bool) :
    (participant «rav-hanina-jerusalem-gate» = true) ∧
    ((inPassage «rav-hoshaya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 35).take 5 = ["כי", "ירחק", "ממך", "המקום", "ממילואך"]) ∧
    (countsInside p b = false ↔ (p = false ∧ b = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

end Talmud.ProduceAtTheGateOfJerusalem
