import VerifiedTalmud.Catalog
/-! 137b:2–3. Rav explains the measure of the Mishnah as flesh that covers most of the height of the corona. Most is more than half. He is examined when the limb hardens. If he then looks circumcised nothing more is needed. -/
namespace Talmud.MostOfTheCoronaHeight
open Catalog

def paragraph2 : List String := ["גמ׳", "אמר", "רבי", "אבינא", "א\"ר", "ירמיה", "בר", "אבא", "אמר", "רב", "בשר", "החופה", "את", "רוב", "גובהה", "של", "עטרה:"]
def paragraph3 : List String := ["ואם", "היה", "בעל", "בשר", "וכו':", "אמר", "שמואל", "קטן", "המסורבל", "בבשר", "רואין", "אותו", "כ\"ז", "שמתקשה", "ונראה", "מהול", "אינו", "צריך", "למול", "ואם", "לאו", "צריך", "למול"]

def words : List String := paragraph2 ++ paragraph3
abbrev mostOf (covered height : Nat) : Prop := height < 2 * covered
abbrev mustCut (fleshy looksCircumcisedWhenErect : Bool) := fleshy && !looksCircumcisedWhenErect

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avina» then decide ((words.drop 2).take 2 = ["רבי", "אבינא"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 5).take 3 = ["ירמיה", "בר", "אבא"]) else
  if p = «rav» then decide ((words.drop 8).take 3 = ["אמר", "רב", "בשר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 22).take 3 = ["אמר", "שמואל", "קטן"]) else
  false

theorem textualCase (c : Nat) :
    (inPassage «rabbi-avina» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 6 = ["בשר", "החופה", "את", "רוב", "גובהה", "של"]) ∧
    (¬ mostOf c (2 * c) ∧ mostOf (c + 1) (2 * c)) := by
  refine ⟨by decide, ?_⟩
  unfold mostOf
  omega

theorem consequence (l : Bool) :
    (inPassage «rabbi-avina» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 31).take 5 = ["ונראה", "מהול", "אינו", "צריך", "למול"]) ∧
    (mustCut true l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.MostOfTheCoronaHeight
