import VerifiedTalmud.Catalog
/-! 29b:13–15. Ravina, in Rava’s name, reads the first clause precisely: one’s own mouth binds, others’ mouths do not. The first flag marks one’s own mouth, the second an answered amen. The later clause speaks of one who answered amen, which binds, as Shmuel taught; the earlier clause of one who did not. -/
namespace Talmud.AmenMakesAnOathOfOthersBinding
open Catalog

def paragraph13 : List String := ["אמר", "רבינא", "משמיה", "דרבא", "מתניתין", "דהכא", "נמי", "דיקא", "דקא", "תני", "שבועת", "ביטוי", "נוהגת", "באנשים", "ובנשים", "ברחוקים", "ובקרובים", "בכשרין", "ובפסולין", "בפני", "בית", "דין", "ושלא", "בפני", "בית", "דין", "מפי", "עצמו", "אין", "מפי", "אחרים", "לא", "וקתני", "סיפא", "זה", "וזה", "מושבע", "מפי", "אחרים", "חייב"]
def paragraph14 : List String := ["קשיין", "אהדדי", "אלא", "לאו", "ש\"מ", "הא", "דענה", "אמן", "הא", "דלא", "ענה", "אמן"]
def paragraph15 : List String := ["ואלא", "שמואל", "מאי", "קא", "משמע", "לן", "דוקיא", "דמתניתין", "קא", "משמע", "לן:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev bound (ownMouth answeredAmen : Bool) := ownMouth || answeredAmen

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  if p = «rava» then decide ((words.drop 3).take 1 = ["דרבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 53).take 1 = ["שמואל"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 26).take 6 = ["מפי", "עצמו", "אין", "מפי", "אחרים", "לא"]) ∧
    (bound o false = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 45).take 7 = ["הא", "דענה", "אמן", "הא", "דלא", "ענה", "אמן"]) ∧
    (bound o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.AmenMakesAnOathOfOthersBinding
