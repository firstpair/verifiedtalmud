import VerifiedTalmud.Catalog
/-! 31b:2–3. The flag says the ruling follows Beit Shammai. Rav Huna reports that Beit Shammai forbid feeding the poor demai and Beit Hillel permit it. The flags say the Levite took his tithe while the grain was in stalks, that teruma of the tithe was separated, and that great teruma was separated. If he took it in stalks, great teruma is not owed, so the separated teruma of the tithe suffices. -/
namespace Talmud.FeedingThePoorDemaiAndFirstTithe
open Catalog

def paragraph2 : List String := ["אמר", "רב", "הונא", "תנא", "בית", "שמאי", "אומרים", "אין", "מאכילין", "את", "העניים", "דמאי", "ובית", "הלל", "אומרים", "מאכילין", "את", "העניים", "דמאי:"]
def paragraph3 : List String := ["ובמעשר", "ראשון", "שנטלה", "כו':", "פשיטא", "לא", "צריכא", "שהקדימו", "בשבלין", "ונטלה", "ממנו", "תרומת", "מעשר", "ולא", "נטלה", "ממנו", "תרומה", "גדולה"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayFeedDemai (shammai : Bool) : Bool := !shammai
abbrev reports (p : Person) : Bool := decide (p = «rav-huna»)
abbrev validEiruv (inStalks tookTithe tookGreat : Bool) : Bool := tookTithe && (inStalks || tookGreat)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 12 = ["אמר", "רב", "הונא", "תנא", "בית", "שמאי", "אומרים", "אין", "מאכילין", "את", "העניים", "דמאי"]) ∧
    (reports «rav-huna» = true ∧ mayFeedDemai true = false ∧ mayFeedDemai false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 24).take 8 = ["לא", "צריכא", "שהקדימו", "בשבלין", "ונטלה", "ממנו", "תרומת", "מעשר"]) ∧
    (validEiruv true true false = true ∧ validEiruv false true false = false ∧ validEiruv false true true = true ∧ validEiruv true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FeedingThePoorDemaiAndFirstTithe
