import VerifiedTalmud.Catalog
/-! 112a:10–11. The flags mark Rabbi Yehuda’s view and that the outer strap tore. Rabbi Yehuda rules it pure, so on his view it is no longer a vessel; on the Rabbis’ view it remains one. Rabbi Yoḥanan’s name is supplied in brackets in the text. The flags mark a left shoe worn on the right foot and that the shoe still serves as a shoe. The Gemara limits the mishna’s ruling to a shoe that is a vessel for its own use. -/
namespace Talmud.ShoeWithATornOuterStrap
open Catalog

def paragraph10 : List String := ["והוינן", "בה", "[ר'", "יוחנן]", "אליבא", "דמאן", "אילימא", "אליבא", "דרבנן", "מדלענין", "טומאה", "מנא", "הוי", "לענין", "שבת", "נמי", "מנא", "הוי", "אבל", "לא", "לחליצה", "דלאו", "מנא", "הוא", "והתנן", "חלצה", "של", "שמאל", "בימין", "חליצתה", "כשרה", "ואלא", "אליבא", "דרבי", "יהודה", "מדלענין", "טומאה", "לאו", "מנא", "הוא", "לענין", "שבת", "נמי", "לאו", "מנא", "הוא", "אבל", "לא", "לחליצה", "דמנא", "הוא"]
def paragraph11 : List String := ["אימר", "דאמרי'", "חלצה", "של", "שמאל", "בימין", "חליצת'", "כשרה", "היכא", "דלמילתי'", "מנא", "הוא", "הכא", "למילתיה", "לאו", "מנא", "הוא", "דהא", "אמר", "ר'", "יהודה", "נפסקה", "החיצונה", "טהור", "אלמא", "לאו", "מנא", "הוא", "לעולם", "אליבא", "דר'", "יהודה", "אימא", "וכן", "לחליצה", "והא", "קמשמע", "לן", "דכי", "אמרינן", "חלצה", "של", "שמאל", "בשל", "ימין", "חליצתה", "כשרה", "היכא"]

def words : List String := paragraph10 ++ paragraph11
abbrev isVessel (yehudaView outerTorn : Bool) : Bool := !(yehudaView && outerTorn)
abbrev validHalitza (leftOnRight vesselForItsUse : Bool) : Bool := vesselForItsUse || !leftOnRight

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 3 = ["יוחנן]", "אליבא", "דמאן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 31).take 4 = ["ואלא", "אליבא", "דרבי", "יהודה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 72).take 3 = ["נפסקה", "החיצונה", "טהור"]) ∧
    (isVessel true true = false ∧ isVessel false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 25).take 6 = ["חלצה", "של", "שמאל", "בימין", "חליצתה", "כשרה"]) ∧
    (validHalitza true true = true ∧ validHalitza true false = false ∧ validHalitza false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ShoeWithATornOuterStrap
