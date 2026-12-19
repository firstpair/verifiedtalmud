import VerifiedTalmud.Catalog
/-! 40b:13–14. For the seven ordinary seven-year blocks use zero-based numbering. The block and year determine a unique position and, for years below seven, can be recovered from it. Leave the jubilee year itself aside. In the exchange following Rabbi Abbahu’s question, equal positions can belong to different cycles. At a fixed position an additional cycle changes the date by fifty. The objection assumes the relevant cycle is already understood. -/
namespace Talmud.JubileeAndTheEighthInquiry
open Catalog

def paragraph13 : List String := ["אלא", "לאתויי", "בכמה", "ביובל"]
def paragraph14 : List String := ["היינו", "באיזה", "שבוע", "אלא", "לאתויי", "באיזה", "יובל", "ואידך", "כיון", "דאמר", "באיזה", "שבוע", "לא", "בעי", "באיזה", "יובל:"]

def words : List String := paragraph13 ++ paragraph14
def context40bp11 : List String := ["מגדף", "בה", "רבי", "אבהו", "אימא", "לאתויי", "שמנה", "חקירות", "ושמנה", "חקירות", "מי", "איכא", "אלמה", "לא", "והאיכא", "לאתויי", "בכמה", "בשעה", "ותניא", "נמי", "הכי", "היו", "בודקין", "אותו", "בשמנה", "חקירות"]
def within (week year : Nat) := 7*week + year
def dated (cycle week year : Nat) := 50*cycle + within week year
def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((context40bp11.drop 2).take 2 = ["רבי", "אבהו"]) else
  false

theorem textualCase (i j a b : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 0).take 4 = ["אלא", "לאתויי", "בכמה", "ביובל"] ∧
     (words.drop 4).take 3 = ["היינו", "באיזה", "שבוע"]) ∧
    (((context40bp11.drop 6).take 2 = ["שמנה", "חקירות"]) ∧ (a < 7 → b < 7 → (within i a = within j b ↔ i = j ∧ a = b))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold within
  omega

theorem consequence (c w y : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 7).take 4 = ["אלא", "לאתויי", "באיזה", "יובל"] ∧
     (words.drop 12).take 8 = ["כיון", "דאמר", "באיזה", "שבוע", "לא", "בעי", "באיזה", "יובל:"]) ∧
    (((context40bp11.drop 6).take 2 = ["שמנה", "חקירות"]) ∧ (dated (c+1) w y = dated c w y + 50 ∧ dated (c+1) w y ≠ dated c w y)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold dated
  omega

end Talmud.JubileeAndTheEighthInquiry
