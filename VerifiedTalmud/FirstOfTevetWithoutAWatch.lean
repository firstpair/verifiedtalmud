import VerifiedTalmud.Catalog
/-! 28a:18. The flags mark a day with hallel, with an additional offering and with a wood offering; each one cancels one of the watch’s readings. The first of Tevet has hallel (Ḥanukka) and an additional offering (the New Moon), so whether any reading remains depends only on the wood offering. The flags are as before. Mar Kashisha challenges Rav Ashi on the mishna’s list for the first of Tevet; on a day without hallel a watch reading remains in any case. -/
namespace Talmud.FirstOfTevetWithoutAWatch
open Catalog

def words : List String := ["באחד", "בטבת", "לא", "היה", "בו", "מעמד", "כו':", "אמר", "ליה", "מר", "קשישא", "בריה", "דרב", "חסדא", "לרב", "אשי"]

abbrev anyMaamad (hallel musaf wood : Bool) : Bool := !hallel || !musaf || !wood

def inPassage (p : Person) : Bool :=
  if p = «mar-keshisha-son-of-rav-hisda» then decide ((words.drop 9).take 5 = ["מר", "קשישא", "בריה", "דרב", "חסדא"]) else
  if p = «rav-ashi» then decide ((words.drop 14).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 6 = ["באחד", "בטבת", "לא", "היה", "בו", "מעמד"]) ∧
    (anyMaamad true true w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (m w : Bool) :
    (inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 7).take 9 = ["אמר", "ליה", "מר", "קשישא", "בריה", "דרב", "חסדא", "לרב", "אשי"]) ∧
    (anyMaamad false m w = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

end Talmud.FirstOfTevetWithoutAWatch
