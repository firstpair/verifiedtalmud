import VerifiedTalmud.Catalog
/-! 60b:4–5. Rabbi Yitzḥak reads “east” as east of his son. He is not linked, since the name has several bearers. Rava bar Rav Sheila places the house on the diagonal. He has no catalog entry. -/
namespace Talmud.EastOfHisSon
open Catalog

def paragraph4 : List String := ["א\"ר", "יצחק", "מי", "סברת", "למזרח", "למזרח", "ביתו", "למערב", "למערב", "ביתו", "לא", "למזרח", "למזרח", "בנו", "למערב", "למערב", "בנו."]
def paragraph5 : List String := ["רבא", "בר", "רב", "שילא", "אמר", "אפי'", "תימא", "למזרח", "למזרח", "ביתו", "ולמערב", "למערב", "ביתו", "כגון", "דקאי", "ביתיה", "באלכסונא:"]

def words : List String := paragraph4 ++ paragraph5
abbrev puzzle (eastMeansEastOfHouse houseDiagonal : Bool) := eastMeansEastOfHouse && !houseDiagonal

theorem textualCase (d : Bool) :
    ((words.drop 11).take 6 = ["למזרח", "למזרח", "בנו", "למערב", "למערב", "בנו."]) ∧
    (puzzle false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 30).take 4 = ["כגון", "דקאי", "ביתיה", "באלכסונא:"]) ∧
    (puzzle true d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.EastOfHisSon
