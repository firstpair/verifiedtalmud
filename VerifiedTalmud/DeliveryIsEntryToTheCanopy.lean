import VerifiedTalmud.Catalog
/-! 48b:4. The first flag lets delivery to the husband’s messengers count, the second records delivery, the third the wedding canopy. Read plainly, only the canopy removes her from her father. Her delivery is her entry to the canopy. -/
namespace Talmud.DeliveryIsEntryToTheCanopy
open Catalog

def words : List String := ["איתיביה", "רב", "הונא", "לרב", "אסי", "ואמרי", "לה", "חייא", "בר", "רב", "לרב", "אסי", "לעולם", "היא", "ברשות", "האב", "עד", "שתכנס", "לחופה", "אמר", "להו", "רב", "לאו", "אמינא", "לכו", "לא", "תיזלו", "בתר", "איפכא", "יכול", "לשנויי", "לכו", "מסירתה", "זו", "היא", "כניסתה", "לחופה"]

abbrev inHusbandsAuthority (deliveryCounts delivered canopy : Bool) := canopy || (deliveryCounts && delivered)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 3 = ["איתיביה", "רב", "הונא"]) else
  if p = «rav-assi» then decide ((words.drop 3).take 3 = ["לרב", "אסי", "ואמרי"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 7).take 3 = ["חייא", "בר", "רב"]) else
  if p = «rav» then decide ((words.drop 19).take 3 = ["אמר", "להו", "רב"]) else
  false

theorem textualCase (d c : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 7 = ["לעולם", "היא", "ברשות", "האב", "עד", "שתכנס", "לחופה"]) ∧
    (inHusbandsAuthority false d c = c) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

theorem consequence (c d : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav» = true ∧
     (words.drop 32).take 5 = ["מסירתה", "זו", "היא", "כניסתה", "לחופה"]) ∧
    (inHusbandsAuthority true true c = true ∧ (inHusbandsAuthority true d false = true ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

end Talmud.DeliveryIsEntryToTheCanopy
