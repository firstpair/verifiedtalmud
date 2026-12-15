import VerifiedTalmud.Catalog
/-! 63a:2–4. The first flag marks an animal offered on the altar, the second one sanctified as firstborn. From “ox” alone one would include only what is offered on the altar; the firstborn feature does not help an animal not offered on the altar. Ox, donkey and sheep are three items; with ox and donkey enough, “sheep” is extra and comes to include birds. -/
namespace Talmud.OxDonkeyAndSheepForDoublePayment
open Catalog

def paragraph2 : List String := ["א\"כ", "נכתוב", "רחמנא", "חד", "פרטא"]
def paragraph3 : List String := ["הי", "נכתוב", "רחמנא", "אי", "כתב", "רחמנא", "שור", "הוה", "אמינא", "קרב", "לגבי", "מזבח", "אין", "שאין", "קרב", "לגבי", "מזבח", "לא", "ואי", "כתב", "רחמנא", "חמור", "הוה", "אמינא", "קדוש", "בבכורה", "אין", "שאין", "קדוש", "בבכורה", "לא"]
def paragraph4 : List String := ["אמרי", "א\"כ", "נכתוב", "רחמנא", "שור", "וחמור", "שה", "למה", "לי", "ש\"מ", "לאתויי", "עופות"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev itemsWritten : Nat := 3
abbrev fromOxAlone (altarOffered firstbornHoly : Bool) : Bool := altarOffered
abbrev includesBirds (oxAndDonkeyEnough sheepWritten : Bool) : Bool := oxAndDonkeyEnough && sheepWritten

theorem textualCase (f : Bool) :
    ((words.drop 8).take 10 = ["אי", "כתב", "רחמנא", "שור", "הוה", "אמינא", "קרב", "לגבי", "מזבח", "אין"]) ∧
    (fromOxAlone false f = false ∧ fromOxAlone true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (n : Nat) :
    ((words.drop 38).take 7 = ["נכתוב", "רחמנא", "שור", "וחמור", "שה", "למה", "לי"]) ∧
    (n = itemsWritten → n = 3 ∧ includesBirds true true = true) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  exact ⟨rfl, rfl⟩

end Talmud.OxDonkeyAndSheepForDoublePayment
