import VerifiedTalmud.Catalog
/-! 73a:16–17. The first flag marks that they accepted every mishap that might arise; then even an unusual mishap, the second flag, falls on them. With the river dammed, sailors who accepted every mishap must hire donkeys and bring the sesame across; the second flag marks that acceptance. -/
namespace Talmud.SesameBargeDammedRiver
open Catalog

def paragraph16 : List String := ["רב", "פפא", "ורב", "הונא", "בריה", "דרב", "יהושע", "זבן", "שומשמי", "אגידא", "דנהר", "מלכא", "אגור", "מלחי", "לעבורינהו", "קבילו", "עלייהו", "כל", "אונסא", "דמתיליד", "לסוף", "איסתכר", "נהר", "מלכא"]
def paragraph17 : List String := ["אמרו", "להו", "אגורו", "חמרי", "אפקעינהו", "ניהלן", "דהא", "קבילתו", "עלייכו", "כל", "אונסא", "דמיתליד"]

def words : List String := paragraph16 ++ paragraph17
abbrev sailorsLiable (acceptedEvery unusualMishap : Bool) := acceptedEvery || !unusualMishap
abbrev hireDonkeys (riverDammed acceptedEvery : Bool) := riverDammed && acceptedEvery

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["רב", "פפא", "ורב"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 2).take 5 = ["ורב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 15).take 5 = ["קבילו", "עלייהו", "כל", "אונסא", "דמתיליד"]) ∧
    (sailorsLiable true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 26).take 4 = ["אגורו", "חמרי", "אפקעינהו", "ניהלן"]) ∧
    (hireDonkeys true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SesameBargeDammedRiver
