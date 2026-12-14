import VerifiedTalmud.Catalog
/-! 3b:11–14. Either flag suffices: a place adjacent though unseen, as Rabbi Yirmeya’s place in a valley, or seen though not adjacent, as one on a hilltop. Ten. The definition treats any smaller number as a village. -/
namespace Talmud.AdjacentOrSeenWithTheWalledCity
open Catalog

def paragraph11 : List String := ["גופא", "א\"ר", "יהושע", "בן", "לוי", "כרך", "וכל", "הסמוך", "לו", "וכל", "הנראה", "עמו", "נדון", "ככרך", "תנא", "סמוך", "אע\"פ", "שאינו", "נראה", "נראה", "אע\"פ", "שאינו", "סמוך"]
def paragraph12 : List String := ["בשלמא", "נראה", "אע\"פ", "שאינו", "סמוך", "משכחת", "לה", "כגון", "דיתבה", "בראש", "ההר", "אלא", "סמוך", "אע\"פ", "שאינו", "נראה", "היכי", "משכחת", "לה", "א\"ר", "ירמיה", "שיושבת", "בנחל"]
def paragraph13 : List String := ["וא\"ר", "יהושע", "בן", "לוי", "כרך", "שישב", "ולבסוף", "הוקף", "נדון", "ככפר", "מ\"ט", "דכתיב", "(ויקרא", "כה,", "כט)", "ואיש", "כי", "ימכור", "בית", "מושב", "עיר", "חומה", "שהוקף", "ולבסוף", "ישב", "ולא", "שישב", "ולבסוף", "הוקף"]
def paragraph14 : List String := ["ואמר", "ריב\"ל", "כרך", "שאין", "בו", "עשרה", "בטלנין", "נדון", "ככפר", "מאי", "קמ\"ל", "תנינא", "איזו", "היא", "עיר", "גדולה", "כל", "שיש", "בה", "עשרה", "בטלנין", "פחות", "מכאן", "הרי", "זה", "כפר", "כרך", "איצטריך", "ליה", "אע\"ג", "דמיקלעי", "ליה", "מעלמא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev likeWalledCity (adjacent visible : Bool) := adjacent || visible
abbrev village (idlers : Nat) := decide (idlers < 10)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 2).take 5 = ["יהושע", "בן", "לוי", "כרך", "וכל"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 43).take 2 = ["ירמיה", "שיושבת"]) else
  false

theorem textualCase (a v : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 5).take 9 = ["כרך", "וכל", "הסמוך", "לו", "וכל", "הנראה", "עמו", "נדון", "ככרך"]) ∧
    (likeWalledCity a v = false ↔ a = false ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases v <;> decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 77).take 7 = ["כרך", "שאין", "בו", "עשרה", "בטלנין", "נדון", "ככפר"]) ∧
    (village 9 = true ∧ village 10 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdjacentOrSeenWithTheWalledCity
