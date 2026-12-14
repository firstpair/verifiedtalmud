import VerifiedTalmud.Catalog
/-! 96b:3–5. The flag marks that it was found before the replacement was slaughtered. Then it grazes until blemished and is sold for a peace offering; it is not offered itself. Rabbi Yehoshua had heard two rulings and could not explain them; Rabbi Akiva does. The flag is as above. Found after the slaughter, it is itself offered as a peace offering, and so is its substitute; this resolves the two rulings Rabbi Yehoshua heard. -/
namespace Talmud.LostPaschalLambFound
open Catalog

def paragraph3 : List String := ["מתני׳", "א\"ר", "יהושע", "שמעתי", "שתמורת", "פסח", "קריבה", "ותמורת", "פסח", "אינה", "קריבה", "ואין", "לי", "לפרש"]
def paragraph4 : List String := ["א\"ר", "עקיבא", "אני", "אפרש", "הפסח", "שנמצא", "קודם", "שחיטת", "הפסח", "ירעה", "עד", "שיסתאב", "וימכר", "ויביא", "בדמיו", "שלמים", "וכן", "תמורתו"]
def paragraph5 : List String := ["אחר", "שחיטת", "הפסח", "קרב", "שלמים", "וכן", "תמורתו:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev offeredItself (foundBeforeSlaughter : Bool) := !foundBeforeSlaughter
abbrev substituteOffered (foundBeforeSlaughter : Bool) := offeredItself foundBeforeSlaughter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 2).take 3 = ["יהושע", "שמעתי", "שתמורת"]) else
  if p = «rabbi-akiva» then decide ((words.drop 15).take 3 = ["עקיבא", "אני", "אפרש"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 18).take 8 = ["הפסח", "שנמצא", "קודם", "שחיטת", "הפסח", "ירעה", "עד", "שיסתאב"]) ∧
    (offeredItself true = false ∧ substituteOffered true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 32).take 7 = ["אחר", "שחיטת", "הפסח", "קרב", "שלמים", "וכן", "תמורתו:"]) ∧
    (offeredItself false = true ∧ substituteOffered false = true ∧ (substituteOffered f = !f)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LostPaschalLambFound
