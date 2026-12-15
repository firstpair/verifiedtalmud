import VerifiedTalmud.Catalog
/-! 122b:15–17. The first flag marks a smith’s hammer, the second Rabba’s view. Rav Yehuda permits only a hammer made for nuts. Since shovels are not set aside for children either, Rabba says the mishna speaks of a smith’s hammer used to crack nuts. -/
namespace Talmud.SmithsHammerForTheNuts
open Catalog

def paragraph15 : List String := ["נוטל", "אדם", "קורנס", "כו':", "אמר", "רב", "יהודה", "קורנס", "של", "אגוזין", "לפצע", "בו", "את", "האגוזין", "אבל", "של", "נפחין", "לא"]
def paragraph16 : List String := ["קסבר", "דבר", "שמלאכתו", "לאיסור", "אפילו", "לצורך", "גופו", "אסור"]
def paragraph17 : List String := ["א\"ל", "רבה", "אלא", "מעתה", "סיפא", "דקתני", "ואת", "הרחת", "ואת", "המלגז", "לתת", "עליו", "לקטן", "רחת", "ומלגז", "מי", "מייחדי", "ליה", "לקטן", "אלא", "אמר", "רבה", "קורנס", "של", "נפחין", "לפצע", "בו", "האגוזין"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev mayMove (smithsHammer rabbaView : Bool) : Bool := !smithsHammer || rabbaView

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 27).take 1 = ["רבה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 7).take 11 = ["קורנס", "של", "אגוזין", "לפצע", "בו", "את", "האגוזין", "אבל", "של", "נפחין", "לא"]) ∧
    (mayMove true false = false ∧ mayMove false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 48).take 6 = ["קורנס", "של", "נפחין", "לפצע", "בו", "האגוזין"]) ∧
    (mayMove true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SmithsHammerForTheNuts
