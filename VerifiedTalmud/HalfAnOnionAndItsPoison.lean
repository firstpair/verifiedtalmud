import VerifiedTalmud.Catalog
/-! 29b:3. The first flag marks eating an onion, the second eating it with the poison inside. The baraita forbids it because of the poison in it. The first flag marks his colleagues’ prayer, the second that the hour needed him. He ate half an onion with its poison and nearly died; his colleagues prayed and he lived because the hour needed him. Plain Rabbi Ḥanina is taken to be Rabbi Ḥanina bar Ḥama. -/
namespace Talmud.HalfAnOnionAndItsPoison
open Catalog

def words : List String := ["תנו", "רבנן", "לא", "יאכל", "אדם", "בצל", "מפני", "נחש", "שבו", "ומעשה", "ברבי", "חנינא", "שאכל", "חצי", "בצל", "וחצי", "נחש", "שבו", "וחלה", "ונטה", "למות", "ובקשו", "חביריו", "רחמים", "עליו", "וחיה", "מפני", "שהשעה", "צריכה", "לו:"]

abbrev dangerous (onion withPoison : Bool) : Bool := onion && withPoison
abbrev survived (prayedFor neededByTheHour : Bool) : Bool := prayedFor && neededByTheHour

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 10).take 3 = ["ברבי", "חנינא", "שאכל"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 2).take 7 = ["לא", "יאכל", "אדם", "בצל", "מפני", "נחש", "שבו"]) ∧
    (dangerous true true = true ∧ dangerous o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 25).take 5 = ["וחיה", "מפני", "שהשעה", "צריכה", "לו:"]) ∧
    (survived true true = true ∧ survived p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HalfAnOnionAndItsPoison
