import VerifiedTalmud.Catalog
/-! 122a:16. Under the first opinion only the domestic pig has soft skin that counts like flesh. He treats the wild pig’s skin as soft too. The domestic case remains common ground. -/
namespace Talmud.BoarHideSoftness
open Catalog

def words : List String := ["ועור", "חזיר", "[וכו']:", "במאי", "קמיפלגי", "מר", "סבר", "האי", "אשון", "והאי", "רכיך", "ומר", "סבר", "האי", "נמי", "רכיך:"]

def context122ap10 : List String := ["מתני׳", "אלו", "שעורותיהן", "כבשרן", "עור", "האדם", "ועור", "חזיר", "של", "ישוב", "ר'", "יהודה", "אומר", "אף", "עור", "חזיר", "הבר"]
def treatedAsFlesh (yehuda wild : Bool) := !wild || yehuda
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context122ap10.drop 10).take 7 = ["ר'", "יהודה", "אומר", "אף", "עור", "חזיר", "הבר"]) else
  false

theorem textualCase (wild : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 6 = ["מר", "סבר", "האי", "אשון", "והאי", "רכיך"]) ∧
    (treatedAsFlesh false wild = true ↔ wild = false) := by
  refine ⟨by decide, ?_⟩
  cases wild <;> decide

theorem consequence (wild : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 5 = ["ומר", "סבר", "האי", "נמי", "רכיך:"]) ∧
    (treatedAsFlesh false wild ≠ treatedAsFlesh true wild ↔ wild = true) := by
  refine ⟨by decide, ?_⟩
  cases wild <;> decide

end Talmud.BoarHideSoftness
