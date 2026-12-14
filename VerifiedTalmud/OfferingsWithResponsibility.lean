import VerifiedTalmud.Catalog
/-! 58a:5–6. A true flag means the owner bears responsibility for them. Rabbi Yoḥanan assigns the mishna to this view. Count the lost, the collected and the still to be collected once each. -/
namespace Talmud.OfferingsWithResponsibility
open Catalog

def paragraph5 : List String := ["רבי", "יוחנן", "אמר", "הא", "מני", "ר\"ש", "היא", "דאמר", "קדשים", "שחייב", "באחריותן", "יש", "להן", "אונאה", "ונשבעין", "עליהם"]
def paragraph6 : List String := ["התינח", "עד", "שלא", "נתרמה", "התרומה", "משנתרמה", "התרומה", "קדשים", "שאינו", "חייב", "באחריותן", "נינהו", "דתניא", "תורמין", "על", "האבוד", "ועל", "הגבוי", "ועל", "העתיד", "לגבות"]

def words : List String := paragraph5 ++ paragraph6
abbrev overreaching (responsible : Bool) := responsible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 8 = ["קדשים", "שחייב", "באחריותן", "יש", "להן", "אונאה", "ונשבעין", "עליהם"]) ∧
    (overreaching r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 8 = ["תורמין", "על", "האבוד", "ועל", "הגבוי", "ועל", "העתיד", "לגבות"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OfferingsWithResponsibility
