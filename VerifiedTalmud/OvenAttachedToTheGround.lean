import VerifiedTalmud.Catalog
/-! 125a:8–9. The flags mark an oven piece that still needs breaking and the view of Rabbi Yehuda. For him what still needs breaking is impure and what does not is pure; the Rabbis hold it impure in any case. The flags mark an oven attached to the ground and a verse teaching it remains a vessel. One might think an attached oven is like the ground; the verse teaches that it is impure until broken. -/
namespace Talmud.OvenAttachedToTheGround
open Catalog

def paragraph8 : List String := ["ובמאי", "קמיפלגי", "בהאי", "קרא", "(ויקרא", "יא,", "לה)", "תנור", "וכירים", "יותץ", "טמאים", "הם", "וטמאים", "יהיו", "לכם", "רבי", "יהודה", "סבר", "מחוסר", "נתיצה", "טמא", "שאין", "מחוסר", "נתיצה", "טהור", "ורבנן", "סברי", "טמאים", "יהיו", "לכם", "מ\"מ"]
def paragraph9 : List String := ["ורבנן", "נמי", "הכתיב", "יותץ", "ההוא", "לאידך", "גיסא", "דסלקא", "דעתך", "אמינא", "כיון", "דחבריה", "בארעא", "כגופא", "דארעא", "דמי", "קמ\"ל"]

def words : List String := paragraph8 ++ paragraph9
abbrev impure (needsBreaking yehudaView : Bool) : Bool := !yehudaView || needsBreaking
abbrev stillVessel (attached verseTeaches : Bool) : Bool := !attached || verseTeaches

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 3 = ["רבי", "יהודה", "סבר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 3 = ["מחוסר", "נתיצה", "טמא"]) ∧
    (impure n false = true ∧ impure false true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 41).take 6 = ["כיון", "דחבריה", "בארעא", "כגופא", "דארעא", "דמי"]) ∧
    (stillVessel true v = v ∧ stillVessel false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.OvenAttachedToTheGround
