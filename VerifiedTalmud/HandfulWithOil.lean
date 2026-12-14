import VerifiedTalmud.Catalog
/-! 23a:1–2. The like kind is set aside as if absent, and the other kind then nullifies by majority. Reish Lakish says the priest may even wipe it in the remainder of the log and offer it. -/
namespace Talmud.HandfulWithOil
open Catalog

def paragraph1 : List String := ["אמר", "רבא", "קסבר", "רבי", "יהודה", "כל", "שהוא", "מין", "במינו", "ודבר", "אחר", "סלק", "את", "מינו", "כמי", "שאינו", "ושאינו", "מינו", "רבה", "עליו", "ומבטלו:"]
def paragraph2 : List String := ["איתמר", "קומץ", "דמנחת", "חוטא", "ששמנו", "רבי", "יוחנן", "אומר", "פסול", "וריש", "לקיש", "אמר", "הוא", "עצמו", "משכשכו", "בשירי", "הלוג", "ומעלהו"]

def words : List String := paragraph1 ++ paragraph2
abbrev nullified (sameKind majority : Bool) := !sameKind && majority
abbrev valid (oiled lakishView : Bool) := !oiled || lakishView

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 26).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 30).take 2 = ["וריש", "לקיש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 16).take 5 = ["ושאינו", "מינו", "רבה", "עליו", "ומבטלו:"]) ∧
    (nullified s true = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 26).take 4 = ["רבי", "יוחנן", "אומר", "פסול"]) ∧
    (valid true l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.HandfulWithOil
