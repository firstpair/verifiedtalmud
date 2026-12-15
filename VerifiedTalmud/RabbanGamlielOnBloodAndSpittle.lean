import VerifiedTalmud.Catalog
/-! 79a:1–2. Rabbi Yehuda says in the name of Rabban Gamliel that blood does not nullify blood, nor spittle spittle. The first flag marks a mixture of the same kind, the second a majority. Rava speaks of a bucket pure inside and impure outside: by law any amount of water suffices, and only the Sages’ decree requires more. Taking ten units as the whole and a majority under the decree is the modeling assumption. -/
namespace Talmud.RabbanGamlielOnBloodAndSpittle
open Catalog

def paragraph1 : List String := ["הא", "דידיה", "הא", "דרביה", "דתניא", "רבי", "יהודה", "אומר", "משום", "רבן", "גמליאל", "אין", "דם", "מבטל", "דם", "אין", "רוק", "מבטל", "רוק", "ואין", "מי", "רגלים", "מבטלין", "מי", "רגלים"]
def paragraph2 : List String := ["רבא", "אמר", "בדלי", "שתוכו", "טהור", "וגבו", "טמא", "עסקינן", "דמדינא", "סגי", "להו", "בכל", "דהו"]

def words : List String := paragraph1 ++ paragraph2
abbrev nullifies (sameKind majority : Bool) : Bool := !sameKind && majority
abbrev enough (decree : Bool) (amount : Nat) : Bool := if decree then decide (amount * 2 > 10) else decide (amount > 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 4 = ["דתניא", "רבי", "יהודה", "אומר"]) else
  if p = «rabban-gamliel» then decide ((words.drop 8).take 3 = ["משום", "רבן", "גמליאל"]) else
  if p = «rava» then decide ((words.drop 25).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 4 = ["אין", "דם", "מבטל", "דם"]) ∧
    (nullifies true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 33).take 5 = ["דמדינא", "סגי", "להו", "בכל", "דהו"]) ∧
    (enough false 1 = true ∧ enough true 1 = false ∧ enough true 6 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbanGamlielOnBloodAndSpittle
