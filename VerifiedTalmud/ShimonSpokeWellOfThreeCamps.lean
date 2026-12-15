import VerifiedTalmud.Catalog
/-! 67b:6–7. Since “every zav” is written, “every leper” is written alongside it. The first flag is that “every zav” is written; the second that the wording runs in parallel. Rabbi Shimon derived the three camps well from the verse, so why does Rabbi Yehuda not accept it? The first flag is Rabbi Shimon’s derivation; the second that Rabbi Yehuda accepts it. -/
namespace Talmud.ShimonSpokeWellOfThreeCamps
open Catalog

def paragraph6 : List String := ["וכל", "צרוע", "למה", "לי", "איידי", "דכתיב", "כל", "זב", "כתיב", "נמי", "כל", "צרוע"]
def paragraph7 : List String := ["ורבי", "יהודה", "שפיר", "קאמר", "רבי", "שמעון"]

def words : List String := paragraph6 ++ paragraph7
abbrev needsAllLeper (allZav parallelWording : Bool) : Bool := allZav && parallelWording
abbrev threeCamps (shimonDerivation yehudaAccepts : Bool) : Bool := shimonDerivation && !yehudaAccepts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 2 = ["ורבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 8 = ["איידי", "דכתיב", "כל", "זב", "כתיב", "נמי", "כל", "צרוע"]) ∧
    (needsAllLeper true true = true ∧ needsAllLeper false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 6 = ["ורבי", "יהודה", "שפיר", "קאמר", "רבי", "שמעון"]) ∧
    (threeCamps true false = true ∧ threeCamps d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ShimonSpokeWellOfThreeCamps
