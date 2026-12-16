import VerifiedTalmud.Catalog
/-! 33a:2. The verse supplies a seven-year boundary. The challenge alone does not settle Jubilee observance. Counting from the same origin puts the seventh endpoint one year beyond the sixth. This compares the two numbers in the verse without prescribing an additional year of service. -/
namespace Talmud.SevenYearsInTheObjection
open Catalog

def words : List String := ["ולא", "מנו", "שמיטין", "ויובלות", "והכתיב", "(ירמיהו", "לד,", "יד)", "מקץ", "שבע", "שנים", "תשלחו", "איש", "את", "אחיו", "העברי", "אשר", "ימכר", "לך"]

abbrev release372 (start : Nat) := start + 7

def inPassage (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 5).take 1 = ["(ירמיהו"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «jeremiah» = true ∧
     (words.drop 0).take 4 = ["ולא", "מנו", "שמיטין", "ויובלות"] ∧
     (words.drop 8).take 3 = ["מקץ", "שבע", "שנים"]) ∧
    (release372 s - s = 7) := by
  refine ⟨by decide, ?_⟩
  unfold release372
  omega

theorem consequence (s : Nat) :
    (inPassage «jeremiah» = true ∧
     (words.drop 8).take 8 = ["מקץ", "שבע", "שנים", "תשלחו", "איש", "את", "אחיו", "העברי"]) ∧
    (release372 s = (s+6)+1) := by
  refine ⟨by decide, ?_⟩
  unfold release372
  omega

end Talmud.SevenYearsInTheObjection
