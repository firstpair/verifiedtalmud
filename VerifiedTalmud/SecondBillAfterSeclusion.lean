import VerifiedTalmud.Catalog
/-! 73b:4–6. Rabba bar bar Ḥana in the name of Rabbi Yoḥanan: only when they saw the intercourse; otherwise all agree no second bill is needed. The flags mark seen intercourse and the disputed view. Abaye: the baraita mentions no money, so it cannot be about betrothal by money after intercourse. The flags mark money and intercourse as grounds for concern about betrothal. -/
namespace Talmud.SecondBillAfterSeclusion
open Catalog

def paragraph4 : List String := ["כמאן", "אזלא", "הא", "דאמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "מחלוקת", "כשראוה", "שנבעלה", "אבל", "לא", "ראוה", "שנבעלה", "דברי", "הכל", "אין", "צריכה", "הימנו", "גט", "שני", "כמאן"]
def paragraph5 : List String := ["כדברי", "הכל"]
def paragraph6 : List String := ["מתקיף", "לה", "אביי", "מידי", "כספים", "קתני"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev needsSecondGet (seenIntercourse disputed : Bool) := seenIntercourse && disputed
abbrev betrothalConcern (money intercourse : Bool) := money || intercourse

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 3).take 5 = ["דאמר", "רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 4 = ["אמר", "רבי", "יוחנן", "מחלוקת"]) else
  if p = «abaye» then decide ((words.drop 28).take 3 = ["מתקיף", "לה", "אביי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 11 = ["אבל", "לא", "ראוה", "שנבעלה", "דברי", "הכל", "אין", "צריכה", "הימנו", "גט", "שני"]) ∧
    (needsSecondGet false d = false ∧ needsSecondGet true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 31).take 3 = ["מידי", "כספים", "קתני"]) ∧
    (betrothalConcern false i = i ∧ betrothalConcern true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.SecondBillAfterSeclusion
