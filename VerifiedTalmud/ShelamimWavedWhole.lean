import VerifiedTalmud.Catalog
/-! 62a:18–21. The flags mark a communal peace offering and following Rabbi. He has the whole animal waved as it is; the Rabbis wave only breast and thigh. The second flag marks “infer from it, and from it” — taking all the details from the individual peace offering. Rabbi infers only the waving after slaughter and leaves the manner in its own place. Rav Hamnuna is not linked because the name has several bearers. -/
namespace Talmud.ShelamimWavedWhole
open Catalog

def paragraph18 : List String := ["תנו", "רבנן", "זבחי", "שלמי", "צבור", "טעונין", "תנופה", "לאחר", "שחיטה", "ותנופתן", "כמות", "שהן", "דברי", "רבי", "חכמים", "אומרים", "בחזה", "ושוק"]
def paragraph19 : List String := ["במאי", "קא", "מיפלגי", "אמר", "ליה", "רב", "חסדא", "לרב", "המנונא", "ואמרי", "לה", "רב", "המנונא", "לרב", "חסדא", "בדון", "מינה", "ומינה", "בדון", "מינה", "ואוקי", "באתרה", "קא", "מיפלגי"]
def paragraph20 : List String := ["רבנן", "סברי", "דון", "מינה", "ומינה", "מה", "זבחי", "שלמי", "יחיד", "טעונין", "תנופה", "לאחר", "שחיטה", "אף", "זבחי", "שלמי", "צבור", "טעונין", "תנופה", "לאחר", "שחיטה", "ומינה", "מה", "התם", "בחזה", "ושוק", "אף", "הכא", "נמי", "בחזה", "ושוק"]
def paragraph21 : List String := ["ורבי", "סבר", "דון", "מינה", "ואוקי", "באתרה", "מה", "זבחי", "שלמי", "יחיד", "טעונין", "תנופה", "לאחר", "שחיטה", "אף", "זבחי", "שלמי", "צבור", "טעונין", "תנופה", "לאחר", "שחיטה", "ואוקי", "באתרה", "התם", "הוא", "דחזה", "ושוק", "אבל", "הכא", "כמות", "שהן", "כמות", "שהן", "בחיים"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
abbrev wavedWhole (communal followsRabbi : Bool) := communal && followsRabbi
abbrev breastAndThighOnly (communal dunMinaUMina : Bool) := !communal || dunMinaUMina

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 12).take 3 = ["דברי", "רבי", "חכמים"]) else
  if p = «rav-chisda» then decide ((words.drop 23).take 3 = ["רב", "חסדא", "לרב"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 9).take 5 = ["ותנופתן", "כמות", "שהן", "דברי", "רבי"]) ∧
    (wavedWhole true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 73).take 6 = ["ורבי", "סבר", "דון", "מינה", "ואוקי", "באתרה"]) ∧
    (breastAndThighOnly true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ShelamimWavedWhole
