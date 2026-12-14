import VerifiedTalmud.Catalog
/-! 145a:9. The speaker heard from Rabbi Yirmeya, who heard from Rabbi Zeira, who heard from Rav Ḥiyya bar Ashi, who heard from Rav. Rav is the source and has no teacher in the chain. Four named transmitters (Rav, Rav Ḥiyya bar Ashi, Rabbi Zeira, Rabbi Yirmeya) make three links. -/
namespace Talmud.ChainOfTraditionFromRav
open Catalog

def words : List String := ["א\"ל", "האלהים", "(איוב", "יט,", "כז)", "עיני", "ראו", "ולא", "זר", "(כלו", "כליותי", "בחקי", "וגו')", "מפומיה", "דר'", "ירמיה", "שמיע", "לי", "ור'", "ירמיה", "מר'", "זירא", "ור'", "זירא", "מרב", "חייא", "בר", "אשי", "ורב", "חייא", "בר", "אשי", "מרב:"]

abbrev teacher (p : Person) : Option Person := if p = «rabbi-yirmeyah» then some «rav-zera» else if p = «rav-zera» then some «rav-chiya-b-ashi» else if p = «rav-chiya-b-ashi» then some «rav» else none
abbrev links (transmitters : Nat) : Nat := transmitters - 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 13).take 3 = ["מפומיה", "דר'", "ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 22).take 3 = ["ור'", "זירא", "מרב"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 28).take 5 = ["ורב", "חייא", "בר", "אשי", "מרב:"]) else
  if p = «rav» then decide ((words.drop 32).take 1 = ["מרב:"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 10 = ["ור'", "ירמיה", "מר'", "זירא", "ור'", "זירא", "מרב", "חייא", "בר", "אשי"]) ∧
    (teacher «rabbi-yirmeyah» = some «rav-zera» ∧ teacher «rav-zera» = some «rav-chiya-b-ashi» ∧ teacher «rav-chiya-b-ashi» = some «rav» ∧ teacher «rav» = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 4 = ["עיני", "ראו", "ולא", "זר"]) ∧
    (t = 4 → links t = 3) := by
  refine ⟨by decide, ?_⟩
  unfold links
  omega

end Talmud.ChainOfTraditionFromRav
