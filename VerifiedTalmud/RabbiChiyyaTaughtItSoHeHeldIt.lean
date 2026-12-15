import VerifiedTalmud.Catalog
/-! 9b:6–8. The first flag says one follows Rabbi Ḥiyya’s teaching, the second that the wall protrudes on one side and is flush on the other. Rabbi Yoḥanan does not hold so. The first flag says the sage holds the ruling, the second that he is the one who teaches baraitot. A teacher would not transmit a ruling he rejects, so teaching implies holding. -/
namespace Talmud.RabbiChiyyaTaughtItSoHeHeldIt
open Catalog

def paragraph6 : List String := ["תסתיים", "דר'", "חייא", "הוא", "דאמר", "נידון", "משום", "לחי", "דתני", "רבי", "חייא", "כותל", "שצידו", "אחד", "כנוס", "מחבירו", "בין", "שנראה", "מבחוץ", "ושוה", "מבפנים", "ובין", "שנראה", "מבפנים", "ושוה", "מבחוץ", "נידון", "משום", "לחי", "תסתיים"]
def paragraph7 : List String := ["ורבי", "יוחנן", "מי", "לא", "שמיע", "ליה", "הא", "אלא", "שמיע", "ליה", "ולא", "סבר", "לה", "רבי", "חייא", "נמי", "לא", "סבר", "לה"]
def paragraph8 : List String := ["האי", "מאי", "בשלמא", "ר'", "יוחנן", "לא", "סבר", "לה", "משום", "הכי", "לא", "תני", "לה", "אלא", "ר'", "חייא", "אי", "איתא", "דלא", "סבר", "לה", "למה", "ליה", "למיתנא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev sidePost (chiyyaView recessedOneSide : Bool) : Bool := chiyyaView && recessedOneSide
abbrev teaches (holdsIt isTanna : Bool) : Bool := holdsIt && isTanna

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 9).take 2 = ["רבי", "חייא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 13 = ["בין", "שנראה", "מבחוץ", "ושוה", "מבפנים", "ובין", "שנראה", "מבפנים", "ושוה", "מבחוץ", "נידון", "משום", "לחי"]) ∧
    (sidePost a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 62).take 11 = ["אלא", "ר'", "חייא", "אי", "איתא", "דלא", "סבר", "לה", "למה", "ליה", "למיתנא"]) ∧
    (teaches a b = true → a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RabbiChiyyaTaughtItSoHeHeldIt
