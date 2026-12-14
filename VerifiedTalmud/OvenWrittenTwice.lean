import VerifiedTalmud.Catalog
/-! 63a:11–12. The flags mark baking in an oven and baking on a kupaḥ, tiles or in Arab pits. Only the oven counts. The flags mark a kupaḥ and the doubled word. Rabbi Yehuda reads the repetition as including the kupaḥ; Rabbi Shimon uses one “oven” for baking and the other for consecration. Plain Rabbi Shimon is taken to be Rabbi Shimon bar Yoḥai. -/
namespace Talmud.OvenWrittenTwice
open Catalog

def paragraph11 : List String := ["גמ׳", "תנו", "רבנן", "מאפה", "תנור", "ולא", "מאפה", "כופח", "ולא", "מאפה", "רעפים", "ולא", "מאפה", "יורות", "הערביים"]
def paragraph12 : List String := ["ר'", "יהודה", "אומר", "תנור", "תנור", "שני", "פעמים", "להכשיר", "מאפה", "כופח", "רבי", "שמעון", "אומר", "תנור", "תנור", "שני", "פעמים", "אחד", "שתהא", "אפייתן", "בתנור", "ואחד", "שיהא", "הקדישן", "בתנור"]

def words : List String := paragraph11 ++ paragraph12
abbrev fitFirstTanna (inOven otherDevice : Bool) := inOven && !otherDevice
abbrev yehudaFit (kupah twiceWritten : Bool) := !kupah || twiceWritten

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 3 = ["יהודה", "אומר", "תנור"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 25).take 3 = ["רבי", "שמעון", "אומר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 5 = ["מאפה", "תנור", "ולא", "מאפה", "כופח"]) ∧
    (fitFirstTanna true false = true ∧ fitFirstTanna o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 7 = ["תנור", "תנור", "שני", "פעמים", "להכשיר", "מאפה", "כופח"]) ∧
    (yehudaFit true true = true ∧ yehudaFit true false = false ∧ yehudaFit false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.OvenWrittenTwice
