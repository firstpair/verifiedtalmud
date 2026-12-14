import VerifiedTalmud.Catalog
/-! 23a:2–3. Rav Naḥman first presses this as an objection. The flag records that the gentile is named only as unfit to bring the bill. From the fact that the gentile is disqualified only for bringing the bill, he infers fitness for writing it. -/
namespace Talmud.GentileScribeRetraction
open Catalog

def paragraph2 : List String := ["א\"ל", "רב", "נחמן", "אלא", "מעתה", "עובד", "כוכבים", "וישראל", "עומד", "על", "גביו", "הכי", "נמי", "דכשר", "וכי", "תימא", "ה\"נ", "והתניא", "עובד", "כוכבים", "פסול", "עובד", "כוכבים", "לדעתיה", "דנפשיה", "עבד"]
def paragraph3 : List String := ["הדר", "אמר", "רב", "נחמן", "לאו", "מילתא", "היא", "דאמרי", "דמדקא", "פסיל", "ליה", "לעובד", "כוכבים", "לענין", "הבאה", "מכלל", "דלענין", "כתיבה", "כשר"]

def words : List String := paragraph2 ++ paragraph3
abbrev inferredFit (barredFromBringing : Bool) := barredFromBringing

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 9 = ["עובד", "כוכבים", "וישראל", "עומד", "על", "גביו", "הכי", "נמי", "דכשר"]) ∧
    (inferredFit b = true → b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 34).take 11 = ["דמדקא", "פסיל", "ליה", "לעובד", "כוכבים", "לענין", "הבאה", "מכלל", "דלענין", "כתיבה", "כשר"]) ∧
    (inferredFit true = true ∧ (inferredFit b = false ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.GentileScribeRetraction
