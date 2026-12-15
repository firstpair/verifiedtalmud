import VerifiedTalmud.Catalog
/-! 48a:15. The first flag marks the time after the Sanhedrin ceased, the second singing over wine. Rav Huna son of Rav Yehoshua cites “The elders have ceased from the gate, the young men from their music”: when the elders ceased, song ceased. The flags are as above. The question is from when the verse about song over wine applies; the rule concerns song with wine after the Sanhedrin ceased, not song in general. -/
namespace Talmud.EldersCeasedFromTheGate
open Catalog

def words : List String := ["גמ׳", "וממאי", "דמשבטלה", "סנהדרי", "כתיב", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "דאמר", "קרא", "(איכה", "ה,", "יד)", "זקנים", "משער", "שבתו", "בחורים", "מנגינתם"]

abbrev musicStops (sanhedrinCeased withWine : Bool) : Bool := sanhedrinCeased && withWine

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 5).take 6 = ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 16).take 5 = ["זקנים", "משער", "שבתו", "בחורים", "מנגינתם"]) ∧
    (musicStops true true = true ∧ musicStops false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 1).take 4 = ["וממאי", "דמשבטלה", "סנהדרי", "כתיב"]) ∧
    (musicStops s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.EldersCeasedFromTheGate
