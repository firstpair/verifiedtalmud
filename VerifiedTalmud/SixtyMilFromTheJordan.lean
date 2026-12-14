import VerifiedTalmud.Catalog
/-! 44a:16–17. The Hebrew numeral ס is sixty. Deuteronomy 27:4 commands setting up the stones on crossing the Jordan. The first flag marks the verse that Joshua left nothing undone of what Moses was commanded. If so, the delay cannot be Joshua’s sin; the second flag marks the delay. -/
namespace Talmud.SixtyMilFromTheJordan
open Catalog

def paragraph16 : List String := ["(יהושע", "ז,", "י)", "ויאמר", "ה'", "אל", "יהושע", "קום", "לך", "דריש", "ר'", "שילא", "א\"ל", "הקב\"ה", "שלך", "קשה", "משלהם", "אני", "אמרתי", "(דברים", "כז,", "ד)", "והיה", "בעברכם", "את", "הירדן", "תקימו", "ואתם", "ריחקתם", "ס'", "מיל"]
def paragraph17 : List String := ["בתר", "דנפק", "אוקים", "רב", "אמורא", "עליה", "ודרש", "(יהושע", "יא,", "טו)", "כאשר", "צוה", "ה'", "את", "משה", "עבדו", "כן", "צוה", "משה", "את", "יהושע", "וכן", "עשה", "יהושע", "לא", "הסיר", "דבר", "מכל", "אשר", "צוה", "ה'", "את", "משה"]

def words : List String := paragraph16 ++ paragraph17
abbrev joshuaFaulted (stonesSetUp : Bool) (distanceMil : Nat) : Bool := !stonesSetUp && decide (distanceMil > 0)
abbrev sinOfJoshua (leftNothingUndone delayedStones : Bool) := !leftNothingUndone && delayedStones

def inPassage (p : Person) : Bool :=
  if p = «rabbi-sheila» then decide ((words.drop 9).take 3 = ["דריש", "ר'", "שילא"]) else
  if p = «joshua» then decide ((words.drop 5).take 3 = ["אל", "יהושע", "קום"]) else
  if p = «rav» then decide ((words.drop 33).take 3 = ["אוקים", "רב", "אמורא"]) else
  if p = «moses» then decide ((words.drop 44).take 3 = ["את", "משה", "עבדו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-sheila» = true ∧
     inPassage «joshua» = true ∧
     inPassage «rav» = true ∧
     inPassage «moses» = true ∧
     (words.drop 27).take 4 = ["ואתם", "ריחקתם", "ס'", "מיל"]) ∧
    (joshuaFaulted false 60 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-sheila» = true ∧
     inPassage «joshua» = true ∧
     inPassage «rav» = true ∧
     inPassage «moses» = true ∧
     (words.drop 52).take 6 = ["וכן", "עשה", "יהושע", "לא", "הסיר", "דבר"]) ∧
    (sinOfJoshua true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SixtyMilFromTheJordan
