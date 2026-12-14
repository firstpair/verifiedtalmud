import VerifiedTalmud.Catalog
/-! 67b:6–8. On the evening of the fourteenth, on the fourteenth in the morning, and at the time of removal; he does not allow searching later, for fear one might eat. The model counts the times. The flags mark new grain and a food forbidden at the time. Rabba: new grain is different, so Rabbi Yehuda’s decree against forbidden food in the market does not reach it. Rabbi Yehuda is the Tanna Rabbi Yehuda bar Ilai. -/
namespace Talmud.NewGrainUnlikeLeavenSearch
open Catalog

def paragraph6 : List String := ["גמ׳", "ולא", "גזר", "רבי", "יהודה", "דלמא", "אתי", "למיכל", "מיניה"]
def paragraph7 : List String := ["ורמינהו", "ר'", "יהודה", "אומר", "בודקין", "אור", "ארבעה", "עשר", "ובארבעה", "עשר", "שחרית", "ובשעת", "הביעור", "וחכמים", "אומרים", "לא", "בדק", "כו'"]
def paragraph8 : List String := ["אמר", "רבה", "שאני", "חדש"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev searches (evening morning removal : Nat) : Nat := evening + morning + removal
abbrev decreeApplies (newGrain forbiddenAtTime : Bool) := forbiddenAtTime && !newGrain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 28).take 1 = ["רבה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 13).take 9 = ["בודקין", "אור", "ארבעה", "עשר", "ובארבעה", "עשר", "שחרית", "ובשעת", "הביעור"]) ∧
    (searches 1 1 1 = 3 ∧ searches 1 1 n = 2 + n) := by
  refine ⟨by decide, ?_⟩
  unfold searches
  omega

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 29).take 2 = ["שאני", "חדש"]) ∧
    (decreeApplies false true = true ∧ decreeApplies true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.NewGrainUnlikeLeavenSearch
