import VerifiedTalmud.Catalog
/-! 2b:16–17. A minority that sinned by the court’s ruling brings a ewe or a goat; the court brings no bull for them. The first flag is that they acted on the court’s ruling; the second that they are a minority. Rabbi Yehuda is the one known to read exclusions in this way. The first flag is an exclusionary reading; the second that the baraita is unattributed. -/
namespace Talmud.MinorityLiableByRulingAsYehuda
open Catalog

def paragraph16 : List String := ["אלא", "לאו", "מדלא", "מהדר", "על", "מיעוט", "דמיחייבין", "בשגגת", "מעשה", "ובסוף", "מהדר", "על", "רובא", "לחיובא", "בשגגת", "מעשה", "ש\"מ", "מיעוט", "בהוראה", "חייבין", "הן", "כשבה", "ושעירה", "ושלא", "בהוראה", "בשגגת", "מעשה", "חייבין"]
def paragraph17 : List String := ["מכדי", "תרוייהו", "סתמי", "תנן", "ממאי", "דקמייתא", "ר'", "יהודה", "ובתרייתא", "רבנן", "אימא", "איפכא", "מאן", "שמעת", "ליה", "דדריש", "מיעוטי", "כי", "האי", "גוונא", "רבי", "יהודה", "היא", "דתניא", "רבי", "יהודה", "אומר"]

def words : List String := paragraph16 ++ paragraph17
abbrev minorityBrings (byRuling minority : Bool) : Bool := minority || !byRuling
abbrev yehudaTanna (exclusionaryReading : Bool) (unattributed : Bool) : Bool := exclusionaryReading && unattributed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 48).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 7 = ["ש\"מ", "מיעוט", "בהוראה", "חייבין", "הן", "כשבה", "ושעירה"]) ∧
    (minorityBrings true true = true ∧ minorityBrings b false = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 40).take 11 = ["מאן", "שמעת", "ליה", "דדריש", "מיעוטי", "כי", "האי", "גוונא", "רבי", "יהודה", "היא"]) ∧
    (yehudaTanna true true = true ∧ yehudaTanna false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.MinorityLiableByRulingAsYehuda
