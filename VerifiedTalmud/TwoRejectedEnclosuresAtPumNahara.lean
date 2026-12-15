import VerifiedTalmud.Catalog
/-! 24b:4–6. Abaye counts the existing bank as a partition. Adding another directly above it supplies no new boundary. The proposed frame cannot remain standing under the described traffic. Compare a durable replacement with the same boundary status. -/
namespace Talmud.TwoRejectedEnclosuresAtPumNahara
open Catalog

def paragraph4 : List String := ["ההיא", "רחבה", "דהואי", "בפום", "נהרא", "דחד", "גיסא", "הוה", "פתיח", "למתא", "וחד", "גיסא", "הוה", "פתיח", "לשביל", "של", "כרמים", "ושביל", "של", "כרמים", "הוה", "סליק", "לגודא", "דנהרא"]
def paragraph5 : List String := ["אמר", "אביי", "היכי", "נעביד", "לעביד", "ליה", "מחיצה", "אגודא", "דנהרא", "אין", "עושין", "מחיצה", "על", "גבי", "מחיצה"]
def paragraph6 : List String := ["ולעביד", "ליה", "צורת", "הפתח", "אפומא", "דשביל", "של", "כרמים", "אתו", "גמלי", "שדיין", "ליה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev effective (newBoundary durable : Bool) := newBoundary && durable

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 25).take 1 = ["אביי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 17).take 7 = ["ושביל", "של", "כרמים", "הוה", "סליק", "לגודא", "דנהרא"] ∧
     (words.drop 24).take 4 = ["אמר", "אביי", "היכי", "נעביד"] ∧
     (words.drop 33).take 6 = ["אין", "עושין", "מחיצה", "על", "גבי", "מחיצה"]) ∧
    (effective false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (n : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 39).take 12 = ["ולעביד", "ליה", "צורת", "הפתח", "אפומא", "דשביל", "של", "כרמים", "אתו", "גמלי", "שדיין", "ליה"]) ∧
    (effective n false ≠ effective n true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.TwoRejectedEnclosuresAtPumNahara
