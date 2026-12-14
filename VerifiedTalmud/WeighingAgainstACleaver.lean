import VerifiedTalmud.Catalog
/-! 29a:9. The flags mark Rabbi Yehuda’s view and the joy of the Festival. In this passage he is the stringent one and the Rabbis lenient. The flags mark Rabbi Yehuda’s view and weighing meat against a vessel or cleaver. In the earlier mishna he allows it, while the Rabbis do not look at a scale at all, so each side contradicts itself. -/
namespace Talmud.WeighingAgainstACleaver
open Catalog

def words : List String := ["אלמא", "גבי", "שמחת", "יום", "טוב", "רבי", "יהודה", "לחומרא", "ורבנן", "לקולא", "והא", "אפכא", "שמעינן", "להו", "דתנן", "רבי", "יהודה", "אומר", "שוקל", "אדם", "בשר", "כנגד", "הכלי", "וכנגד", "הקופיץ", "וחכמים", "אומרים", "אין", "משגיחין", "בכף", "מאזנים", "כל", "עיקר", "אלמא", "ר'", "יהודה", "לקולא", "ורבנן", "לחומרא", "קשיא", "דר'", "יהודה", "אדר'", "יהודה", "קשיא", "דרבנן", "אדרבנן"]

abbrev stringentHere (yehuda festivalJoy : Bool) := yehuda && festivalJoy
abbrev mayWeigh (yehuda againstVessel : Bool) := yehuda && againstVessel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 3 = ["רבי", "יהודה", "לחומרא"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 5 = ["רבי", "יהודה", "לחומרא", "ורבנן", "לקולא"]) ∧
    (stringentHere true true = true ∧ stringentHere false j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 5 = ["שוקל", "אדם", "בשר", "כנגד", "הכלי"]) ∧
    (mayWeigh true true = true ∧ mayWeigh false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.WeighingAgainstACleaver
