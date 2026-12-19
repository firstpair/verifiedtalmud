import VerifiedTalmud.Catalog
/-! 96b:4–8. For a thigh with the specified shape, compare Rabbi Yehuda’s full extent with Shmuel’s restriction on the Rabbis’ reading. Exclude the outer nerve and distinguish the separate exclusion where the spoon-shaped part is absent. Take the imparted flavor test, illustrated by meat in turnips, as an input. In a mixture of pieces, failure to identify the forbidden one restricts all the pieces, whereas broth still depends on flavor. -/
namespace Talmud.ExtentOfTheNerveAndFlavor
open Catalog

def paragraph4 : List String := ["ורבנן", "ההוא", "דפשיט", "איסוריה", "בכוליה", "ירך", "לאפוקי", "חיצון", "דלא", "ולעולם", "שעל", "הכף"]
def paragraph5 : List String := ["והאי", "כף", "מיבעי", "ליה", "למעוטי", "עוף", "דלית", "ליה", "כף", "תרי", "כף", "כתיבי:"]
def paragraph6 : List String := ["מתני׳", "ירך", "שנתבשל", "בה", "גיד", "הנשה", "אם", "יש", "בה", "בנותן", "טעם", "הרי", "זו", "אסורה", "כיצד", "משערין", "אותה", "כבשר", "בלפת"]
def paragraph7 : List String := ["גיד", "הנשה", "שנתבשל", "עם", "הגידים", "בזמן", "שמכירו", "בנותן", "טעם", "ואם", "לאו", "כולן", "אסורין", "והרוטב", "בנותן", "טעם"]
def paragraph8 : List String := ["וכן", "חתיכה", "של", "נבלה", "וכן", "חתיכה", "של", "דג", "טמא", "שנתבשלה", "עם", "החתיכות", "בזמן", "שמכירן", "בנותן", "טעם", "ואם", "לאו", "כולן", "אסורות", "והרוטב", "בנותן", "טעם:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
def context96bp3 : List String := ["ורבנן", "ההוא", "מיבעי", "ליה", "לכדשמואל", "דאמר", "שמואל", "לא", "אסרה", "תורה", "אלא", "שעל", "כף", "הירך", "ור'", "יהודה", "הירך", "כתיב", "דכולה", "ירך"]
def included (whole inner onSpoon hasSpoon : Bool) :=
  hasSpoon && inner && (whole || onSpoon)
def mixture (recognized flavor : Bool) := (!recognized || flavor, flavor)
def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context96bp3.drop 5).take 2 = ["דאמר", "שמואל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context96bp3.drop 14).take 2 = ["ור'", "יהודה"]) else
  false

theorem textualCase (i p h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 3 = ["לאפוקי", "חיצון", "דלא"] ∧
     (words.drop 9).take 3 = ["ולעולם", "שעל", "הכף"] ∧
     (words.drop 21).take 3 = ["תרי", "כף", "כתיבי:"]) ∧
    (included true i p h ≠ included false i p h ↔ i = true ∧ p = false ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> cases h <;> decide

theorem consequence (r f : Bool) :
    ((words.drop 30).take 5 = ["אם", "יש", "בה", "בנותן", "טעם"] ∧
     (words.drop 41).take 2 = ["כבשר", "בלפת"] ∧
     (words.drop 48).take 4 = ["בזמן", "שמכירו", "בנותן", "טעם"] ∧
     (words.drop 71).take 4 = ["בזמן", "שמכירן", "בנותן", "טעם"]) ∧
    ((mixture r f).1 ≠ (mixture r f).2 ↔ r = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

end Talmud.ExtentOfTheNerveAndFlavor
