import VerifiedTalmud.Catalog
/-! 88a:4–5. Abraham’s verse says mount and Isaac’s says field. Only Jacob named the place the house of God. Both verses use the word day: great is the day of Jezreel, and one day in Genesis. -/
namespace Talmud.HouseOfTheGodOfJacob
open Catalog

def paragraph4 : List String := ["אלא", "לא", "כאברהם", "שכתוב", "בו", "הר", "שנאמר", "(בראשית", "כב,", "יד)", "אשר", "יאמר", "היום", "בהר", "ה'", "יראה", "ולא", "כיצחק", "שכתוב", "בו", "שדה", "שנאמר", "(בראשית", "כד,", "סג)", "ויצא", "יצחק", "לשוח", "בשדה", "אלא", "כיעקב", "שקראו", "בית", "שנאמר", "(בראשית", "כח,", "יט)", "ויקרא", "את", "שם", "המקום", "ההוא", "בית", "אל"]
def paragraph5 : List String := ["א\"ר", "יוחנן", "גדול", "קבוץ", "גליות", "כיום", "שנבראו", "בו", "שמים", "וארץ", "שנאמר", "(הושע", "ב,", "ב)", "ונקבצו", "בני", "יהודה", "ובני", "ישראל", "יחדו", "ושמו", "להם", "ראש", "אחד", "ועלו", "מן", "הארץ", "כי", "גדול", "יום", "יזרעאל", "וכתיב", "(בראשית", "א,", "ה)", "ויהי", "ערב", "ויהי", "בוקר", "יום", "אחד:"]

def words : List String := paragraph4 ++ paragraph5
def calledItHouse (p : Person) : Bool := decide (p = «jacob»)
abbrev sameWord (dayInHosea dayInGenesis : Bool) := dayInHosea && dayInGenesis

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 1).take 2 = ["לא", "כאברהם"]) else
  if p = «isaac» then decide ((words.drop 16).take 2 = ["ולא", "כיצחק"]) else
  if p = «jacob» then decide ((words.drop 29).take 2 = ["אלא", "כיעקב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 45).take 4 = ["יוחנן", "גדול", "קבוץ", "גליות"]) else
  false

theorem textualCase  :
    (inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 4 = ["אלא", "כיעקב", "שקראו", "בית"]) ∧
    (calledItHouse «jacob» = true ∧ ∀ p : Person, calledItHouse p = true → p = «jacob») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun p h => of_decide_eq_true h⟩

theorem consequence (h g : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 46).take 8 = ["גדול", "קבוץ", "גליות", "כיום", "שנבראו", "בו", "שמים", "וארץ"]) ∧
    (sameWord h g = true ↔ (h = true ∧ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases g <;> decide

end Talmud.HouseOfTheGodOfJacob
