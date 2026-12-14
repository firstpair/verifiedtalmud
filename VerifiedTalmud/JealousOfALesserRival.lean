import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 55a:2–5. The flags mark a second wife and one lesser than the first. A wife is jealous only of a lesser rival, so God’s jealousy shows the idols are nothing. The reply is given by ר"ג, Rabban Gamliel, not linked: the catalog does not settle which Rabban Gamliel. The flags mark a deposit made without witnesses and a trustworthy keeper. The trusted man would not deny the deposit because one fool acted improperly; so afflictions leave on their appointed day even at an idol. -/
namespace Talmud.JealousOfALesserRival
open Catalog

def paragraph2 : List String := ["שאל", "אגריפס", "שר", "צבא", "את", "ר\"ג", "כתיב", "בתורתכם", "(דברים", "ד,", "כד)", "כי", "ה'", "אלהיך", "אש", "אכלה", "הוא", "אל", "קנא", "כלום", "מתקנא", "אלא", "חכם", "בחכם", "וגבור", "בגבור", "ועשיר", "בעשיר"]
def paragraph3 : List String := ["אמר", "לו", "אמשול", "לך", "משל", "למה\"ד", "לאדם", "שנשא", "אשה", "על", "אשתו", "חשובה", "ממנה", "אין", "מתקנאה", "בה", "פחותה", "ממנה", "מתקנאה", "בה"]
def paragraph4 : List String := ["א\"ל", "זונין", "לר\"ע", "לבי", "ולבך", "ידע", "דעבודת", "כוכבים", "לית", "בה", "מששא", "והא", "קחזינן", "גברי", "דאזלי", "כי", "מתברי", "ואתו", "כי", "מצמדי", "מ\"ט"]
def paragraph5 : List String := ["אמר", "לו", "אמשול", "לך", "משל", "למה\"ד", "לאדם", "נאמן", "שהיה", "בעיר", "וכל", "בני", "עירו", "היו", "מפקידין", "אצלו", "שלא", "בעדים", "ובא", "אדם", "אחד", "והפקיד", "לו", "בעדים", "פעם", "אחד", "שכח", "והפקיד", "אצלו", "שלא", "בעדים", "אמרה", "לו", "אשתו", "בוא", "ונכפרנו", "אמר", "לה", "וכי", "מפני", "ששוטה", "זה", "עשה", "שלא", "כהוגן", "אנו", "נאבד", "את", "אמונתינו"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev jealous (secondWife lesser : Bool) := secondWife && lesser
abbrev denies (noWitnesses trusted : Bool) := noWitnesses && !trusted

def inPassage (p : Person) : Bool :=
  if p = «agrippas-the-general» then decide ((words.drop 1).take 3 = ["אגריפס", "שר", "צבא"]) else
  if p = «zunin» then decide ((words.drop 49).take 1 = ["זונין"]) else
  if p = «rabbi-akiva» then decide ((words.drop 50).take 1 = ["לר\"ע"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «agrippas-the-general» = true ∧
     inPassage «zunin» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 44).take 4 = ["פחותה", "ממנה", "מתקנאה", "בה"]) ∧
    (jealous true true = true ∧ jealous s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «agrippas-the-general» = true ∧
     inPassage «zunin» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 107).take 7 = ["וכי", "מפני", "ששוטה", "זה", "עשה", "שלא", "כהוגן"]) ∧
    (denies true true = false ∧ denies false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.JealousOfALesserRival
