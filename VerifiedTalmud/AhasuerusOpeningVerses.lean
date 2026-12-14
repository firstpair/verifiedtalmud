import VerifiedTalmud.Catalog
/-! 11a:10–11. Rav reads the opening word of the scroll as two exclamations. Shmuel matches five phrases of the verse with five periods, one each. -/
namespace Talmud.AhasuerusOpeningVerses
open Catalog

def paragraph10 : List String := ["ויהי", "בימי", "אחשורוש", "אמר", "רב", "ויי", "והי", "הדא", "דכתיב", "(דברים", "כח,", "סח)", "והתמכרתם", "שם", "לאויביך", "לעבדים", "ולשפחות", "וגו'"]
def paragraph11 : List String := ["ושמואל", "אמר", "(ויקרא", "כו,", "מד)", "לא", "מאסתים", "ולא", "געלתים", "לכלותם", "לא", "מאסתים", "בימי", "יוונים", "ולא", "געלתים", "בימי", "נבוכדנצר", "לכלותם", "בימי", "המן", "להפר", "בריתי", "אתם", "בימי", "פרסיים", "כי", "אני", "ה'", "אלהיהם", "בימי", "גוג", "ומגוג"]

def words : List String := paragraph10 ++ paragraph11


def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 2 = ["אמר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 18).take 1 = ["ושמואל"]) else
  if p = «ahasuerus» then decide ((words.drop 2).take 1 = ["אחשורוש"]) else
  if p = «haman» then decide ((words.drop 38).take 1 = ["המן"]) else
  if p = «nebuchadnezzar» then decide ((words.drop 35).take 1 = ["נבוכדנצר"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «ahasuerus» = true ∧
     inPassage «haman» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 5).take 2 = ["ויי", "והי"]) ∧
    (w = 2 → w - 1 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c p : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «ahasuerus» = true ∧
     inPassage «haman» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 30).take 2 = ["בימי", "יוונים"] ∧
     (words.drop 34).take 2 = ["בימי", "נבוכדנצר"] ∧
     (words.drop 37).take 2 = ["בימי", "המן"] ∧
     (words.drop 42).take 2 = ["בימי", "פרסיים"] ∧
     (words.drop 48).take 3 = ["בימי", "גוג", "ומגוג"]) ∧
    (c = 5 → p = c → c + p = 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AhasuerusOpeningVerses
