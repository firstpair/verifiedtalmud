import VerifiedTalmud.Catalog
/-! 26b:1–3. The first flag marks a small oven, the second that its making is finished. One handbreadth, as girls’ toy ovens are made. -/
namespace Talmud.ToyOvenOfAHandbreadth
open Catalog

def paragraph1 : List String := ["תנורי", "בנות", "טפח", "דתניא", "תנור", "תחלתו", "ארבעה", "ושיריו", "ד'", "דברי", "רבי", "מאיר"]
def paragraph2 : List String := ["וחכמים", "אומרים", "במה", "דברים", "אמורים", "בגדול", "אבל", "בקטן", "תחלתו", "כל", "שהוא", "משתגמר", "מלאכתו", "ושיריו", "ברובו"]
def paragraph3 : List String := ["וכמה", "כל", "שהוא", "אמר", "רבי", "ינאי", "טפח", "שכן", "עושין", "תנורי", "בנות", "טפח", "בפלוגתא", "לא", "קמיירי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev susceptible (smallOven finished : Bool) := smallOven && finished
abbrev toyOvenSize (handbreadths : Nat) : Prop := 1 ≤ handbreadths

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 9).take 3 = ["דברי", "רבי", "מאיר"]) else
  if p = «rabbi-yannai» then decide ((words.drop 30).take 4 = ["אמר", "רבי", "ינאי", "טפח"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 19).take 6 = ["בקטן", "תחלתו", "כל", "שהוא", "משתגמר", "מלאכתו"]) ∧
    (susceptible true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (t : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 33).take 6 = ["טפח", "שכן", "עושין", "תנורי", "בנות", "טפח"]) ∧
    (t = 1 → toyOvenSize t) := by
  refine ⟨by decide, ?_⟩
  unfold toyOvenSize
  omega

end Talmud.ToyOvenOfAHandbreadth
