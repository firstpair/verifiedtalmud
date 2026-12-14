import VerifiedTalmud.Catalog
/-! 10a:5–7. Agent 0 is an ox and 1 a pit; the flag takes Rabbi Yehuda’s view. The Rabbis exempt a pit from damage to vessels. The baraita may follow Rabbi Yehuda, who holds the owner of a pit liable for vessels, so on his view the stringency does not exist. -/
namespace Talmud.VesselsDamagedInAPit
open Catalog

def paragraph5 : List String := ["וליתני", "חומר", "בשור", "מבבור", "שהשור", "חייב", "בו", "את", "הכלים", "מה", "שאין", "כן", "בבור"]
def paragraph6 : List String := ["הא", "מני", "ר'", "יהודה", "היא", "דמחייב", "על", "נזקי", "כלים", "בבור"]
def paragraph7 : List String := ["אי", "רבי", "יהודה", "אימא", "סיפא", "חומר", "באש", "מבבור", "שהאש", "דרכה", "לילך", "ולהזיק", "ומועד", "לאכול", "בין", "דבר", "הראוי", "לה", "ובין", "דבר", "שאינו", "ראוי", "לה", "מה", "שאין", "כן", "בבור", "דבר", "הראוי", "לה", "מאי", "נינהו", "עצים", "דבר", "שאין", "ראוי", "לה", "מאי", "נינהו", "כלים", "מה", "שאין", "כן", "בבור", "אי", "ר'", "יהודה", "הא", "אמרת", "מחייב", "היה", "ר'", "יהודה", "על", "נזקי", "כלים", "בבור"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev liableForVessels (agent : Nat) (yehudaView : Bool) : Bool := agent == 0 || yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 9 = ["שהשור", "חייב", "בו", "את", "הכלים", "מה", "שאין", "כן", "בבור"]) ∧
    (liableForVessels 0 y = true ∧ liableForVessels 1 false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 5 = ["דמחייב", "על", "נזקי", "כלים", "בבור"]) ∧
    (liableForVessels 1 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VesselsDamagedInAPit
